use std::str::FromStr;

use jiff::{SignedDuration, Timestamp};
use telorite::{
    prelude::*,
    types::{ChatMember, ChatPermissions, UserId},
    utils::command::BotCommands,
};

// Derive BotCommands to parse text with a command into this enumeration.
//
// 1. `rename_rule = "lowercase"` turns all the commands into lowercase letters.
// 2. `description = "..."` specifies a text before all the commands.
//
// That is, you can just call Command::descriptions() to get a description of
// your commands in this format:
// %GENERAL-DESCRIPTION%
// %PREFIX%%COMMAND% - %DESCRIPTION%

/// Use commands in format /%command% %num% %unit%
#[derive(BotCommands, Clone)]
#[command(rename_rule = "lowercase", parse_with = "split")]
enum Command {
    /// Kick user from chat.
    Kick,
    /// Ban user in chat.
    Ban {
        time: u64,
        unit: UnitOfTime,
    },
    /// Mute user in chat.
    Mute {
        time: u64,
        unit: UnitOfTime,
    },
    Help,
}

#[derive(Clone)]
enum UnitOfTime {
    Seconds,
    Minutes,
    Hours,
}

impl FromStr for UnitOfTime {
    type Err = &'static str;
    fn from_str(s: &str) -> Result<Self, <Self as FromStr>::Err> {
        match s {
            "h" | "hours" => Ok(UnitOfTime::Hours),
            "m" | "minutes" => Ok(UnitOfTime::Minutes),
            "s" | "seconds" => Ok(UnitOfTime::Seconds),
            _ => Err("Allowed units: h, m, s"),
        }
    }
}

#[tokio::main]
async fn main() {
    pretty_env_logger::init();
    log::info!("Starting admin bot...");

    let bot = telorite::Bot::from_env();

    Command::repl(bot, action).await;
}

// Only a directly identified, non-bot user in a group can request moderation.
// A sender chat (including anonymous administrators) is not an authenticated
// individual actor for this example.
fn moderation_actor(msg: &Message) -> Option<UserId> {
    if !(msg.chat.is_group() || msg.chat.is_supergroup()) || msg.sender_chat.is_some() {
        return None;
    }
    msg.from.as_ref().filter(|user| !user.is_bot).map(|user| user.id)
}

fn can_moderate(member: &ChatMember, actor: UserId) -> bool {
    member.user.id == actor && member.kind.can_restrict_members()
}

async fn action(bot: Bot, msg: Message, cmd: Command) -> ResponseResult<()> {
    // Help remains available to everyone. Require the caller's current
    // restriction capability, not merely the bot's own privileges, for every
    // mutating command. An unavailable membership lookup is a denial.
    if !matches!(&cmd, Command::Help) {
        let authorized = match moderation_actor(&msg) {
            Some(actor) => bot
                .get_chat_member(msg.chat.id, actor)
                .await
                .is_ok_and(|member| can_moderate(&member, actor)),
            None => false,
        };
        if !authorized {
            bot.send_message("You do not have verified permission to restrict members.")
                .chat_id(msg.chat.id)
                .await?;
            return Ok(());
        }
    }
    let ban = matches!(cmd, Command::Ban { .. });
    match cmd {
        Command::Help => {
            bot.send_message(Command::descriptions().to_string()).chat_id(msg.chat.id).await?;
        }
        Command::Kick => kick_user(bot, msg).await?,
        Command::Ban { time, unit } | Command::Mute { time, unit } => {
            let until = calc_restrict_time(time, unit)
                .and_then(|duration| msg.date.checked_add(duration).ok());
            let Some(until) = until else {
                bot.send_message("Restriction duration is out of range.")
                    .chat_id(msg.chat.id)
                    .await?;
                return Ok(());
            };
            if ban {
                ban_user(bot, msg, until).await?;
            } else {
                mute_user(bot, msg, until).await?;
            }
        }
    };

    Ok(())
}

// Kick a user with a replied message.
async fn kick_user(bot: Bot, msg: Message) -> ResponseResult<()> {
    match msg.reply_to_message() {
        Some(replied) => {
            // bot.unban_chat_member can also kicks a user from a group chat.
            bot.unban_chat_member(msg.chat.id, replied.from.as_ref().unwrap().id).await?;
        }
        None => {
            bot.send_message("Use this command in reply to another message")
                .chat_id(msg.chat.id)
                .await?;
        }
    }
    Ok(())
}

// Ban a user with replied message.
async fn ban_user(bot: Bot, msg: Message, until: Timestamp) -> ResponseResult<()> {
    match msg.reply_to_message() {
        Some(replied) => {
            bot.kick_chat_member(
                msg.chat.id,
                replied.from.as_ref().expect("Must be MessageKind::Common").id,
            )
            .until_date(until)
            .await?;
        }
        None => {
            bot.send_message("Use this command in a reply to another message!")
                .chat_id(msg.chat.id)
                .await?;
        }
    }
    Ok(())
}

// Mute a user with a replied message.
async fn mute_user(bot: Bot, msg: Message, until: Timestamp) -> ResponseResult<()> {
    match msg.reply_to_message() {
        Some(replied) => {
            bot.restrict_chat_member(
                msg.chat.id,
                replied.from.as_ref().expect("Must be MessageKind::Common").id,
                ChatPermissions::empty(),
            )
            .until_date(until)
            .await?;
        }
        None => {
            bot.send_message("Use this command in a reply to another message!")
                .chat_id(msg.chat.id)
                .await?;
        }
    }
    Ok(())
}

// Convert the user's duration without wrapping its integer representation.
fn calc_restrict_time(time: u64, unit: UnitOfTime) -> Option<SignedDuration> {
    let factor = match unit {
        UnitOfTime::Seconds => 1,
        UnitOfTime::Minutes => 60,
        UnitOfTime::Hours => 3600,
    };
    Some(SignedDuration::from_secs(i64::try_from(time.checked_mul(factor)?).ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;

    #[test]
    fn moderation_requires_matching_actor_with_restriction_capability() {
        let user = json!({"id": 7, "is_bot": false, "first_name": "Fixture"});
        let owner: ChatMember = serde_json::from_value(json!({
            "user": user.clone(), "status": "creator", "is_anonymous": false
        }))
        .unwrap();
        let member: ChatMember =
            serde_json::from_value(json!({"user": user, "status": "member"})).unwrap();
        assert!(can_moderate(&owner, UserId(7)));
        assert!(!can_moderate(&owner, UserId(8)));
        assert!(!can_moderate(&member, UserId(7)));
    }

    #[test]
    fn moderation_requires_a_direct_group_actor() {
        let base = json!({
            "message_id": 1, "date": 1,
            "chat": {"id": -7, "type": "group", "title": "Fixture"},
            "from": {"id": 7, "is_bot": false, "first_name": "Fixture"},
            "text": "/help"
        });
        let parse = |value| serde_json::from_value::<Message>(value).unwrap();
        assert_eq!(moderation_actor(&parse(base.clone())), Some(UserId(7)));
        let mut anonymous = base.clone();
        anonymous["sender_chat"] = json!({"id": -7, "type": "group", "title": "Fixture"});
        assert_eq!(moderation_actor(&parse(anonymous)), None);
        let mut missing = base.clone();
        missing.as_object_mut().unwrap().remove("from");
        assert_eq!(moderation_actor(&parse(missing)), None);
        let mut bot = base;
        bot["from"]["is_bot"] = json!(true);
        assert_eq!(moderation_actor(&parse(bot)), None);
    }
}
