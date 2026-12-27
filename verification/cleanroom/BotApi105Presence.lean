import Lean

namespace DocContract

inductive Presence where
  | required | optional | unknown
  deriving DecidableEq, Repr

inductive WireType where
  | str | integer | number | bool | trueOnly | falseOnly | unknown
  | reference (name : String)
  | array (element : WireType)
  | union (alternatives : List WireType)
  deriving Repr

structure Field where
  name : String
  presence : Presence
  ty : WireType
  deriving Repr

def RequiredPresent (fields : List Field) (actual : List String) : Prop :=
  ∀ f ∈ fields, f.presence = .required → f.name ∈ actual

-- Type acceptance is intentionally supplied by a separate wire adapter.
-- References do not encode role semantics, e.g. User is not "human".
def KnownTypes (accepts : WireType → String → Prop)
    (fields : List Field) (actual : List (String × String)) : Prop :=
  ∀ f ∈ fields, ∀ pair ∈ actual, pair.1 = f.name →
    (match f.ty with | .unknown => True | _ => accepts f.ty pair.2)

-- Optionality never establishes arbitrary cross-field co-existence,
-- nor whether a missing or present optional field is semantically valid.
theorem required_member (fields : List Field) (actual : List String)
    (f : Field) (member : f ∈ fields) (required : f.presence = .required)
    (h : RequiredPresent fields actual) : f.name ∈ actual :=
  h f member required

end DocContract

namespace DocContract

-- object Update
def schema0 : List Field := [
  { name := "update_id", presence := .required, ty := .integer },
  { name := "message", presence := .optional, ty := (.reference "Message") },
  { name := "edited_message", presence := .optional, ty := (.reference "Message") },
  { name := "channel_post", presence := .optional, ty := (.reference "Message") },
  { name := "edited_channel_post", presence := .optional, ty := (.reference "Message") },
  { name := "business_connection", presence := .optional, ty := (.reference "BusinessConnection") },
  { name := "business_message", presence := .optional, ty := (.reference "Message") },
  { name := "edited_business_message", presence := .optional, ty := (.reference "Message") },
  { name := "deleted_business_messages", presence := .optional, ty := (.reference "BusinessMessagesDeleted") },
  { name := "guest_message", presence := .optional, ty := (.reference "Message") },
  { name := "message_reaction", presence := .optional, ty := (.reference "MessageReactionUpdated") },
  { name := "message_reaction_count", presence := .optional, ty := (.reference "MessageReactionCountUpdated") },
  { name := "inline_query", presence := .optional, ty := (.reference "InlineQuery") },
  { name := "chosen_inline_result", presence := .optional, ty := (.reference "ChosenInlineResult") },
  { name := "callback_query", presence := .optional, ty := (.reference "CallbackQuery") },
  { name := "widget_query", presence := .optional, ty := (.reference "WidgetQuery") },
  { name := "shared_widget_query", presence := .optional, ty := (.reference "SharedWidgetQuery") },
  { name := "shipping_query", presence := .optional, ty := (.reference "ShippingQuery") },
  { name := "pre_checkout_query", presence := .optional, ty := (.reference "PreCheckoutQuery") },
  { name := "purchased_paid_media", presence := .optional, ty := (.reference "PaidMediaPurchased") },
  { name := "poll", presence := .optional, ty := (.reference "Poll") },
  { name := "poll_answer", presence := .optional, ty := (.reference "PollAnswer") },
  { name := "my_chat_member", presence := .optional, ty := (.reference "ChatMemberUpdated") },
  { name := "chat_member", presence := .optional, ty := (.reference "ChatMemberUpdated") },
  { name := "chat_join_request", presence := .optional, ty := (.reference "ChatJoinRequest") },
  { name := "chat_boost", presence := .optional, ty := (.reference "ChatBoostUpdated") },
  { name := "removed_chat_boost", presence := .optional, ty := (.reference "ChatBoostRemoved") },
  { name := "managed_bot", presence := .optional, ty := (.reference "ManagedBotUpdated") },
  { name := "subscription", presence := .optional, ty := (.reference "BotSubscriptionUpdated") },
  { name := "stopped_message_generation", presence := .optional, ty := (.reference "MessageGenerationStopped") }
]
example (actual : List String) (h : RequiredPresent schema0 actual) : "update_id" ∈ actual := by
  apply h { name := "update_id", presence := .required, ty := .integer }
  · simp [schema0]
  · rfl

-- method getUpdates
def schema1 : List Field := [
  { name := "offset", presence := .optional, ty := .integer },
  { name := "limit", presence := .optional, ty := .integer },
  { name := "timeout", presence := .optional, ty := .integer },
  { name := "allowed_updates", presence := .optional, ty := (.array .str) }
]

-- method setWebhook
def schema2 : List Field := [
  { name := "url", presence := .required, ty := .str },
  { name := "certificate", presence := .optional, ty := (.reference "InputFile") },
  { name := "ip_address", presence := .optional, ty := .str },
  { name := "max_connections", presence := .optional, ty := .integer },
  { name := "allowed_updates", presence := .optional, ty := (.array .str) },
  { name := "drop_pending_updates", presence := .optional, ty := .bool },
  { name := "secret_token", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema2 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema2]
  · rfl

-- method deleteWebhook
def schema3 : List Field := [
  { name := "drop_pending_updates", presence := .optional, ty := .bool }
]

-- object WebhookInfo
def schema4 : List Field := [
  { name := "url", presence := .required, ty := .str },
  { name := "has_custom_certificate", presence := .required, ty := .bool },
  { name := "pending_update_count", presence := .required, ty := .integer },
  { name := "ip_address", presence := .optional, ty := .str },
  { name := "last_error_date", presence := .optional, ty := .integer },
  { name := "last_error_message", presence := .optional, ty := .str },
  { name := "last_synchronization_error_date", presence := .optional, ty := .integer },
  { name := "max_connections", presence := .optional, ty := .integer },
  { name := "allowed_updates", presence := .optional, ty := (.array .str) }
]
example (actual : List String) (h : RequiredPresent schema4 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema4]
  · rfl
example (actual : List String) (h : RequiredPresent schema4 actual) : "has_custom_certificate" ∈ actual := by
  apply h { name := "has_custom_certificate", presence := .required, ty := .bool }
  · simp [schema4]
  · rfl
example (actual : List String) (h : RequiredPresent schema4 actual) : "pending_update_count" ∈ actual := by
  apply h { name := "pending_update_count", presence := .required, ty := .integer }
  · simp [schema4]
  · rfl

-- object BotFullInfo
def schema5 : List Field := [
  { name := "id", presence := .required, ty := .integer },
  { name := "is_bot", presence := .required, ty := .trueOnly },
  { name := "first_name", presence := .required, ty := .str },
  { name := "username", presence := .optional, ty := .str },
  { name := "active_usernames", presence := .optional, ty := (.array .str) },
  { name := "can_join_groups", presence := .required, ty := .bool },
  { name := "can_read_all_group_messages", presence := .required, ty := .bool },
  { name := "supports_guest_queries", presence := .required, ty := .bool },
  { name := "supports_inline_queries", presence := .required, ty := .bool },
  { name := "inline_query_placeholder", presence := .optional, ty := .str },
  { name := "needs_inline_query_location", presence := .required, ty := .bool },
  { name := "can_connect_to_business", presence := .required, ty := .bool },
  { name := "has_main_web_app", presence := .required, ty := .bool },
  { name := "has_topics_enabled", presence := .required, ty := .bool },
  { name := "allows_users_to_create_topics", presence := .required, ty := .bool },
  { name := "has_topic_sidebar", presence := .required, ty := .bool },
  { name := "can_manage_bots", presence := .required, ty := .bool },
  { name := "supports_join_request_queries", presence := .required, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema5 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "is_bot" ∈ actual := by
  apply h { name := "is_bot", presence := .required, ty := .trueOnly }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "first_name" ∈ actual := by
  apply h { name := "first_name", presence := .required, ty := .str }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "can_join_groups" ∈ actual := by
  apply h { name := "can_join_groups", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "can_read_all_group_messages" ∈ actual := by
  apply h { name := "can_read_all_group_messages", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "supports_guest_queries" ∈ actual := by
  apply h { name := "supports_guest_queries", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "supports_inline_queries" ∈ actual := by
  apply h { name := "supports_inline_queries", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "needs_inline_query_location" ∈ actual := by
  apply h { name := "needs_inline_query_location", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "can_connect_to_business" ∈ actual := by
  apply h { name := "can_connect_to_business", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "has_main_web_app" ∈ actual := by
  apply h { name := "has_main_web_app", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "has_topics_enabled" ∈ actual := by
  apply h { name := "has_topics_enabled", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "allows_users_to_create_topics" ∈ actual := by
  apply h { name := "allows_users_to_create_topics", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "has_topic_sidebar" ∈ actual := by
  apply h { name := "has_topic_sidebar", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "can_manage_bots" ∈ actual := by
  apply h { name := "can_manage_bots", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl
example (actual : List String) (h : RequiredPresent schema5 actual) : "supports_join_request_queries" ∈ actual := by
  apply h { name := "supports_join_request_queries", presence := .required, ty := .bool }
  · simp [schema5]
  · rfl

-- object User
def schema6 : List Field := [
  { name := "id", presence := .required, ty := .integer },
  { name := "is_bot", presence := .required, ty := .bool },
  { name := "first_name", presence := .required, ty := .str },
  { name := "last_name", presence := .optional, ty := .str },
  { name := "username", presence := .optional, ty := .str },
  { name := "language_code", presence := .optional, ty := .str },
  { name := "is_premium", presence := .optional, ty := .trueOnly },
  { name := "added_to_attachment_menu", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema6 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema6]
  · rfl
example (actual : List String) (h : RequiredPresent schema6 actual) : "is_bot" ∈ actual := by
  apply h { name := "is_bot", presence := .required, ty := .bool }
  · simp [schema6]
  · rfl
example (actual : List String) (h : RequiredPresent schema6 actual) : "first_name" ∈ actual := by
  apply h { name := "first_name", presence := .required, ty := .str }
  · simp [schema6]
  · rfl

-- object Chat
def schema7 : List Field := [
  { name := "id", presence := .required, ty := .integer },
  { name := "type", presence := .required, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "username", presence := .optional, ty := .str },
  { name := "first_name", presence := .optional, ty := .str },
  { name := "last_name", presence := .optional, ty := .str },
  { name := "is_forum", presence := .optional, ty := .trueOnly },
  { name := "is_direct_messages", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema7 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema7]
  · rfl
example (actual : List String) (h : RequiredPresent schema7 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema7]
  · rfl

-- object ChatFullInfo
def schema8 : List Field := [
  { name := "id", presence := .required, ty := .integer },
  { name := "type", presence := .required, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "username", presence := .optional, ty := .str },
  { name := "first_name", presence := .optional, ty := .str },
  { name := "last_name", presence := .optional, ty := .str },
  { name := "is_forum", presence := .optional, ty := .trueOnly },
  { name := "is_direct_messages", presence := .optional, ty := .trueOnly },
  { name := "accent_color_id", presence := .required, ty := .integer },
  { name := "max_reaction_count", presence := .required, ty := .integer },
  { name := "photo", presence := .optional, ty := (.reference "ChatPhoto") },
  { name := "active_usernames", presence := .optional, ty := (.array .str) },
  { name := "birthdate", presence := .optional, ty := (.reference "Birthdate") },
  { name := "business_intro", presence := .optional, ty := (.reference "BusinessIntro") },
  { name := "business_location", presence := .optional, ty := (.reference "BusinessLocation") },
  { name := "business_opening_hours", presence := .optional, ty := (.reference "BusinessOpeningHours") },
  { name := "personal_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "parent_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "available_reactions", presence := .optional, ty := (.array (.reference "ReactionType")) },
  { name := "background_custom_emoji_id", presence := .optional, ty := .str },
  { name := "profile_accent_color_id", presence := .optional, ty := .integer },
  { name := "profile_background_custom_emoji_id", presence := .optional, ty := .str },
  { name := "emoji_status_custom_emoji_id", presence := .optional, ty := .str },
  { name := "emoji_status_expiration_date", presence := .optional, ty := .integer },
  { name := "bio", presence := .optional, ty := .str },
  { name := "has_private_forwards", presence := .optional, ty := .trueOnly },
  { name := "has_restricted_voice_and_video_messages", presence := .optional, ty := .trueOnly },
  { name := "join_to_send_messages", presence := .optional, ty := .trueOnly },
  { name := "join_by_request", presence := .optional, ty := .trueOnly },
  { name := "description", presence := .optional, ty := .str },
  { name := "invite_link", presence := .optional, ty := .str },
  { name := "pinned_message", presence := .optional, ty := (.reference "Message") },
  { name := "permissions", presence := .optional, ty := (.reference "ChatPermissions") },
  { name := "accepted_gift_types", presence := .required, ty := (.reference "AcceptedGiftTypes") },
  { name := "can_send_paid_media", presence := .optional, ty := .trueOnly },
  { name := "slow_mode_delay", presence := .optional, ty := .integer },
  { name := "unrestrict_boost_count", presence := .optional, ty := .integer },
  { name := "message_auto_delete_time", presence := .optional, ty := .integer },
  { name := "has_aggressive_anti_spam_enabled", presence := .optional, ty := .trueOnly },
  { name := "has_hidden_members", presence := .optional, ty := .trueOnly },
  { name := "has_protected_content", presence := .optional, ty := .trueOnly },
  { name := "has_visible_history", presence := .optional, ty := .trueOnly },
  { name := "sticker_set_name", presence := .optional, ty := .str },
  { name := "can_set_sticker_set", presence := .optional, ty := .trueOnly },
  { name := "custom_emoji_sticker_set_name", presence := .optional, ty := .str },
  { name := "linked_chat_id", presence := .optional, ty := .integer },
  { name := "location", presence := .optional, ty := (.reference "ChatLocation") },
  { name := "rating", presence := .optional, ty := (.reference "UserRating") },
  { name := "first_profile_audio", presence := .optional, ty := (.reference "Audio") },
  { name := "unique_gift_colors", presence := .optional, ty := (.reference "UniqueGiftColors") },
  { name := "paid_message_star_count", presence := .optional, ty := .integer },
  { name := "guard_bot", presence := .optional, ty := (.reference "User") },
  { name := "community", presence := .optional, ty := (.reference "Community") },
  { name := "ton_wallet_card", presence := .optional, ty := (.reference "TonWalletCard") },
  { name := "share_theme", presence := .optional, ty := (.reference "ChatShareTheme") }
]
example (actual : List String) (h : RequiredPresent schema8 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema8]
  · rfl
example (actual : List String) (h : RequiredPresent schema8 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema8]
  · rfl
example (actual : List String) (h : RequiredPresent schema8 actual) : "accent_color_id" ∈ actual := by
  apply h { name := "accent_color_id", presence := .required, ty := .integer }
  · simp [schema8]
  · rfl
example (actual : List String) (h : RequiredPresent schema8 actual) : "max_reaction_count" ∈ actual := by
  apply h { name := "max_reaction_count", presence := .required, ty := .integer }
  · simp [schema8]
  · rfl
example (actual : List String) (h : RequiredPresent schema8 actual) : "accepted_gift_types" ∈ actual := by
  apply h { name := "accepted_gift_types", presence := .required, ty := (.reference "AcceptedGiftTypes") }
  · simp [schema8]
  · rfl

-- object Message
def schema9 : List Field := [
  { name := "message_id", presence := .required, ty := .integer },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic", presence := .optional, ty := (.reference "DirectMessagesTopic") },
  { name := "from", presence := .optional, ty := (.reference "User") },
  { name := "sender_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "sender_boost_count", presence := .optional, ty := .integer },
  { name := "sender_business_bot", presence := .optional, ty := (.reference "User") },
  { name := "sender_tag", presence := .optional, ty := .str },
  { name := "receiver_user", presence := .optional, ty := (.reference "User") },
  { name := "ephemeral_message_id", presence := .optional, ty := .integer },
  { name := "date", presence := .required, ty := .integer },
  { name := "guest_query_id", presence := .optional, ty := .str },
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "forward_origin", presence := .optional, ty := (.reference "MessageOrigin") },
  { name := "is_topic_message", presence := .optional, ty := .trueOnly },
  { name := "is_automatic_forward", presence := .optional, ty := .trueOnly },
  { name := "reply_to_message", presence := .optional, ty := (.reference "Message") },
  { name := "external_reply", presence := .optional, ty := (.reference "ExternalReplyInfo") },
  { name := "quote", presence := .optional, ty := (.reference "TextQuote") },
  { name := "reply_to_story", presence := .optional, ty := (.reference "Story") },
  { name := "reply_to_checklist_task_id", presence := .optional, ty := .integer },
  { name := "reply_to_poll_option_id", presence := .optional, ty := .str },
  { name := "via_bot", presence := .optional, ty := (.reference "User") },
  { name := "guest_bot_caller_user", presence := .optional, ty := (.reference "User") },
  { name := "guest_bot_caller_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "edit_date", presence := .optional, ty := .integer },
  { name := "has_protected_content", presence := .optional, ty := .trueOnly },
  { name := "is_from_offline", presence := .optional, ty := .trueOnly },
  { name := "is_paid_post", presence := .optional, ty := .trueOnly },
  { name := "media_group_id", presence := .optional, ty := .str },
  { name := "author_signature", presence := .optional, ty := .str },
  { name := "paid_star_count", presence := .optional, ty := .integer },
  { name := "text", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "link_preview_options", presence := .optional, ty := (.reference "LinkPreviewOptions") },
  { name := "suggested_post_info", presence := .optional, ty := (.reference "SuggestedPostInfo") },
  { name := "effect_id", presence := .optional, ty := .str },
  { name := "rich_message", presence := .optional, ty := (.reference "RichMessage") },
  { name := "animation", presence := .optional, ty := (.reference "Animation") },
  { name := "audio", presence := .optional, ty := (.reference "Audio") },
  { name := "document", presence := .optional, ty := (.reference "Document") },
  { name := "live_photo", presence := .optional, ty := (.reference "LivePhoto") },
  { name := "paid_media", presence := .optional, ty := (.reference "PaidMediaInfo") },
  { name := "photo", presence := .optional, ty := (.array (.reference "PhotoSize")) },
  { name := "sticker", presence := .optional, ty := (.reference "Sticker") },
  { name := "story", presence := .optional, ty := (.reference "Story") },
  { name := "video", presence := .optional, ty := (.reference "Video") },
  { name := "video_note", presence := .optional, ty := (.reference "VideoNote") },
  { name := "voice", presence := .optional, ty := (.reference "Voice") },
  { name := "widget", presence := .optional, ty := (.reference "Widget") },
  { name := "caption", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .trueOnly },
  { name := "has_media_spoiler", presence := .optional, ty := .trueOnly },
  { name := "checklist", presence := .optional, ty := (.reference "Checklist") },
  { name := "contact", presence := .optional, ty := (.reference "Contact") },
  { name := "dice", presence := .optional, ty := (.reference "Dice") },
  { name := "game", presence := .optional, ty := (.reference "Game") },
  { name := "poll", presence := .optional, ty := (.reference "Poll") },
  { name := "venue", presence := .optional, ty := (.reference "Venue") },
  { name := "location", presence := .optional, ty := (.reference "Location") },
  { name := "new_chat_members", presence := .optional, ty := (.array (.reference "User")) },
  { name := "left_chat_member", presence := .optional, ty := (.reference "User") },
  { name := "chat_owner_left", presence := .optional, ty := (.reference "ChatOwnerLeft") },
  { name := "chat_owner_changed", presence := .optional, ty := (.reference "ChatOwnerChanged") },
  { name := "new_chat_title", presence := .optional, ty := .str },
  { name := "new_chat_photo", presence := .optional, ty := (.array (.reference "PhotoSize")) },
  { name := "delete_chat_photo", presence := .optional, ty := .trueOnly },
  { name := "group_chat_created", presence := .optional, ty := .trueOnly },
  { name := "supergroup_chat_created", presence := .optional, ty := .trueOnly },
  { name := "channel_chat_created", presence := .optional, ty := .trueOnly },
  { name := "message_auto_delete_timer_changed", presence := .optional, ty := (.reference "MessageAutoDeleteTimerChanged") },
  { name := "migrate_to_chat_id", presence := .optional, ty := .integer },
  { name := "migrate_from_chat_id", presence := .optional, ty := .integer },
  { name := "pinned_message", presence := .optional, ty := (.reference "MaybeInaccessibleMessage") },
  { name := "invoice", presence := .optional, ty := (.reference "Invoice") },
  { name := "successful_payment", presence := .optional, ty := (.reference "SuccessfulPayment") },
  { name := "refunded_payment", presence := .optional, ty := (.reference "RefundedPayment") },
  { name := "users_shared", presence := .optional, ty := (.reference "UsersShared") },
  { name := "chat_shared", presence := .optional, ty := (.reference "ChatShared") },
  { name := "gift", presence := .optional, ty := (.reference "GiftInfo") },
  { name := "unique_gift", presence := .optional, ty := (.reference "UniqueGiftInfo") },
  { name := "gift_upgrade_sent", presence := .optional, ty := (.reference "GiftInfo") },
  { name := "connected_website", presence := .optional, ty := .str },
  { name := "write_access_allowed", presence := .optional, ty := (.reference "WriteAccessAllowed") },
  { name := "passport_data", presence := .optional, ty := (.reference "PassportData") },
  { name := "proximity_alert_triggered", presence := .optional, ty := (.reference "ProximityAlertTriggered") },
  { name := "boost_added", presence := .optional, ty := (.reference "ChatBoostAdded") },
  { name := "chat_background_set", presence := .optional, ty := (.reference "ChatBackground") },
  { name := "checklist_tasks_done", presence := .optional, ty := (.reference "ChecklistTasksDone") },
  { name := "checklist_tasks_added", presence := .optional, ty := (.reference "ChecklistTasksAdded") },
  { name := "community_chat_added", presence := .optional, ty := (.reference "CommunityChatAdded") },
  { name := "community_chat_joined", presence := .optional, ty := (.reference "CommunityChatJoined") },
  { name := "community_chat_removed", presence := .optional, ty := (.reference "CommunityChatRemoved") },
  { name := "direct_message_price_changed", presence := .optional, ty := (.reference "DirectMessagePriceChanged") },
  { name := "forum_topic_created", presence := .optional, ty := (.reference "ForumTopicCreated") },
  { name := "forum_topic_edited", presence := .optional, ty := (.reference "ForumTopicEdited") },
  { name := "forum_topic_closed", presence := .optional, ty := (.reference "ForumTopicClosed") },
  { name := "forum_topic_reopened", presence := .optional, ty := (.reference "ForumTopicReopened") },
  { name := "general_forum_topic_hidden", presence := .optional, ty := (.reference "GeneralForumTopicHidden") },
  { name := "general_forum_topic_unhidden", presence := .optional, ty := (.reference "GeneralForumTopicUnhidden") },
  { name := "giveaway_created", presence := .optional, ty := (.reference "GiveawayCreated") },
  { name := "giveaway", presence := .optional, ty := (.reference "Giveaway") },
  { name := "giveaway_winners", presence := .optional, ty := (.reference "GiveawayWinners") },
  { name := "giveaway_completed", presence := .optional, ty := (.reference "GiveawayCompleted") },
  { name := "managed_bot_created", presence := .optional, ty := (.reference "ManagedBotCreated") },
  { name := "paid_message_price_changed", presence := .optional, ty := (.reference "PaidMessagePriceChanged") },
  { name := "paid_messages_waived", presence := .optional, ty := (.reference "PaidMessagesWaived") },
  { name := "poll_option_added", presence := .optional, ty := (.reference "PollOptionAdded") },
  { name := "poll_option_deleted", presence := .optional, ty := (.reference "PollOptionDeleted") },
  { name := "suggested_post_approved", presence := .optional, ty := (.reference "SuggestedPostApproved") },
  { name := "suggested_post_approval_failed", presence := .optional, ty := (.reference "SuggestedPostApprovalFailed") },
  { name := "suggested_post_declined", presence := .optional, ty := (.reference "SuggestedPostDeclined") },
  { name := "suggested_post_paid", presence := .optional, ty := (.reference "SuggestedPostPaid") },
  { name := "suggested_post_refunded", presence := .optional, ty := (.reference "SuggestedPostRefunded") },
  { name := "ton_wallet_transfer", presence := .optional, ty := (.reference "TonWalletTransfer") },
  { name := "video_chat_scheduled", presence := .optional, ty := (.reference "VideoChatScheduled") },
  { name := "video_chat_started", presence := .optional, ty := (.reference "VideoChatStarted") },
  { name := "video_chat_ended", presence := .optional, ty := (.reference "VideoChatEnded") },
  { name := "video_chat_participants_invited", presence := .optional, ty := (.reference "VideoChatParticipantsInvited") },
  { name := "web_app_data", presence := .optional, ty := (.reference "WebAppData") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema9 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema9]
  · rfl
example (actual : List String) (h : RequiredPresent schema9 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema9]
  · rfl
example (actual : List String) (h : RequiredPresent schema9 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema9]
  · rfl

-- object MessageId
def schema10 : List Field := [
  { name := "message_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema10 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema10]
  · rfl

-- object InaccessibleMessage
def schema11 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "date", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema11 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema11]
  · rfl
example (actual : List String) (h : RequiredPresent schema11 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema11]
  · rfl
example (actual : List String) (h : RequiredPresent schema11 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema11]
  · rfl

-- object MessageEntity
def schema12 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "offset", presence := .required, ty := .integer },
  { name := "length", presence := .required, ty := .integer },
  { name := "url", presence := .optional, ty := .str },
  { name := "user", presence := .optional, ty := (.reference "User") },
  { name := "language", presence := .optional, ty := .str },
  { name := "custom_emoji_id", presence := .optional, ty := .str },
  { name := "unix_time", presence := .optional, ty := .integer },
  { name := "date_time_format", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema12 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema12]
  · rfl
example (actual : List String) (h : RequiredPresent schema12 actual) : "offset" ∈ actual := by
  apply h { name := "offset", presence := .required, ty := .integer }
  · simp [schema12]
  · rfl
example (actual : List String) (h : RequiredPresent schema12 actual) : "length" ∈ actual := by
  apply h { name := "length", presence := .required, ty := .integer }
  · simp [schema12]
  · rfl

-- object TextQuote
def schema13 : List Field := [
  { name := "text", presence := .required, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "rich_texts", presence := .optional, ty := (.array (.reference "RichText")) },
  { name := "position", presence := .required, ty := .integer },
  { name := "is_manual", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema13 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema13]
  · rfl
example (actual : List String) (h : RequiredPresent schema13 actual) : "position" ∈ actual := by
  apply h { name := "position", presence := .required, ty := .integer }
  · simp [schema13]
  · rfl

-- object ExternalReplyInfo
def schema14 : List Field := [
  { name := "origin", presence := .required, ty := (.reference "MessageOrigin") },
  { name := "chat", presence := .optional, ty := (.reference "Chat") },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "link_preview_options", presence := .optional, ty := (.reference "LinkPreviewOptions") },
  { name := "animation", presence := .optional, ty := (.reference "Animation") },
  { name := "audio", presence := .optional, ty := (.reference "Audio") },
  { name := "document", presence := .optional, ty := (.reference "Document") },
  { name := "live_photo", presence := .optional, ty := (.reference "LivePhoto") },
  { name := "paid_media", presence := .optional, ty := (.reference "PaidMediaInfo") },
  { name := "photo", presence := .optional, ty := (.array (.reference "PhotoSize")) },
  { name := "sticker", presence := .optional, ty := (.reference "Sticker") },
  { name := "story", presence := .optional, ty := (.reference "Story") },
  { name := "video", presence := .optional, ty := (.reference "Video") },
  { name := "video_note", presence := .optional, ty := (.reference "VideoNote") },
  { name := "voice", presence := .optional, ty := (.reference "Voice") },
  { name := "widget", presence := .optional, ty := (.reference "Widget") },
  { name := "has_media_spoiler", presence := .optional, ty := .trueOnly },
  { name := "checklist", presence := .optional, ty := (.reference "Checklist") },
  { name := "contact", presence := .optional, ty := (.reference "Contact") },
  { name := "dice", presence := .optional, ty := (.reference "Dice") },
  { name := "game", presence := .optional, ty := (.reference "Game") },
  { name := "giveaway", presence := .optional, ty := (.reference "Giveaway") },
  { name := "giveaway_winners", presence := .optional, ty := (.reference "GiveawayWinners") },
  { name := "invoice", presence := .optional, ty := (.reference "Invoice") },
  { name := "location", presence := .optional, ty := (.reference "Location") },
  { name := "poll", presence := .optional, ty := (.reference "Poll") },
  { name := "venue", presence := .optional, ty := (.reference "Venue") }
]
example (actual : List String) (h : RequiredPresent schema14 actual) : "origin" ∈ actual := by
  apply h { name := "origin", presence := .required, ty := (.reference "MessageOrigin") }
  · simp [schema14]
  · rfl

-- object ReplyParameters
def schema15 : List Field := [
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "ephemeral_message_id", presence := .optional, ty := .integer },
  { name := "allow_sending_without_reply", presence := .optional, ty := .bool },
  { name := "quote", presence := .optional, ty := .str },
  { name := "quote_parse_mode", presence := .optional, ty := .str },
  { name := "quote_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "quote_rich_texts", presence := .optional, ty := (.array (.reference "RichText")) },
  { name := "quote_position", presence := .optional, ty := .integer },
  { name := "checklist_task_id", presence := .optional, ty := .integer },
  { name := "poll_option_id", presence := .optional, ty := .str }
]

-- object EphemeralMessageParameters
def schema16 : List Field := [
  { name := "receiver_user_id", presence := .optional, ty := .integer },
  { name := "callback_query_id", presence := .optional, ty := .str },
  { name := "replace_callback_query_message", presence := .optional, ty := .bool }
]

-- object MessageOriginUser
def schema17 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "date", presence := .required, ty := .integer },
  { name := "sender_user", presence := .required, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema17 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema17]
  · rfl
example (actual : List String) (h : RequiredPresent schema17 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema17]
  · rfl
example (actual : List String) (h : RequiredPresent schema17 actual) : "sender_user" ∈ actual := by
  apply h { name := "sender_user", presence := .required, ty := (.reference "User") }
  · simp [schema17]
  · rfl

-- object MessageOriginHiddenUser
def schema18 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "date", presence := .required, ty := .integer },
  { name := "sender_user_name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema18 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema18]
  · rfl
example (actual : List String) (h : RequiredPresent schema18 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema18]
  · rfl
example (actual : List String) (h : RequiredPresent schema18 actual) : "sender_user_name" ∈ actual := by
  apply h { name := "sender_user_name", presence := .required, ty := .str }
  · simp [schema18]
  · rfl

-- object MessageOriginChat
def schema19 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "date", presence := .required, ty := .integer },
  { name := "sender_chat", presence := .required, ty := (.reference "Chat") },
  { name := "author_signature", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema19 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema19]
  · rfl
example (actual : List String) (h : RequiredPresent schema19 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema19]
  · rfl
example (actual : List String) (h : RequiredPresent schema19 actual) : "sender_chat" ∈ actual := by
  apply h { name := "sender_chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema19]
  · rfl

-- object MessageOriginChannel
def schema20 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "date", presence := .required, ty := .integer },
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "author_signature", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema20 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema20]
  · rfl
example (actual : List String) (h : RequiredPresent schema20 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema20]
  · rfl
example (actual : List String) (h : RequiredPresent schema20 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema20]
  · rfl
example (actual : List String) (h : RequiredPresent schema20 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema20]
  · rfl

-- object PhotoSize
def schema21 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "width", presence := .required, ty := .integer },
  { name := "height", presence := .required, ty := .integer },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema21 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema21]
  · rfl
example (actual : List String) (h : RequiredPresent schema21 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema21]
  · rfl
example (actual : List String) (h : RequiredPresent schema21 actual) : "width" ∈ actual := by
  apply h { name := "width", presence := .required, ty := .integer }
  · simp [schema21]
  · rfl
example (actual : List String) (h : RequiredPresent schema21 actual) : "height" ∈ actual := by
  apply h { name := "height", presence := .required, ty := .integer }
  · simp [schema21]
  · rfl

-- object Animation
def schema22 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "width", presence := .required, ty := .integer },
  { name := "height", presence := .required, ty := .integer },
  { name := "duration", presence := .required, ty := .integer },
  { name := "thumbnail", presence := .optional, ty := (.reference "PhotoSize") },
  { name := "file_name", presence := .optional, ty := .str },
  { name := "mime_type", presence := .optional, ty := .str },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema22 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema22]
  · rfl
example (actual : List String) (h : RequiredPresent schema22 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema22]
  · rfl
example (actual : List String) (h : RequiredPresent schema22 actual) : "width" ∈ actual := by
  apply h { name := "width", presence := .required, ty := .integer }
  · simp [schema22]
  · rfl
example (actual : List String) (h : RequiredPresent schema22 actual) : "height" ∈ actual := by
  apply h { name := "height", presence := .required, ty := .integer }
  · simp [schema22]
  · rfl
example (actual : List String) (h : RequiredPresent schema22 actual) : "duration" ∈ actual := by
  apply h { name := "duration", presence := .required, ty := .integer }
  · simp [schema22]
  · rfl

-- object Audio
def schema23 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "duration", presence := .required, ty := .integer },
  { name := "performer", presence := .optional, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "file_name", presence := .optional, ty := .str },
  { name := "mime_type", presence := .optional, ty := .str },
  { name := "file_size", presence := .optional, ty := .integer },
  { name := "thumbnail", presence := .optional, ty := (.reference "PhotoSize") }
]
example (actual : List String) (h : RequiredPresent schema23 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema23]
  · rfl
example (actual : List String) (h : RequiredPresent schema23 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema23]
  · rfl
example (actual : List String) (h : RequiredPresent schema23 actual) : "duration" ∈ actual := by
  apply h { name := "duration", presence := .required, ty := .integer }
  · simp [schema23]
  · rfl

-- object Document
def schema24 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "thumbnail", presence := .optional, ty := (.reference "PhotoSize") },
  { name := "file_name", presence := .optional, ty := .str },
  { name := "mime_type", presence := .optional, ty := .str },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema24 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema24]
  · rfl
example (actual : List String) (h : RequiredPresent schema24 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema24]
  · rfl

-- object LivePhoto
def schema25 : List Field := [
  { name := "photo", presence := .optional, ty := (.array (.reference "PhotoSize")) },
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "width", presence := .required, ty := .integer },
  { name := "height", presence := .required, ty := .integer },
  { name := "duration", presence := .required, ty := .integer },
  { name := "mime_type", presence := .optional, ty := .str },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema25 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema25]
  · rfl
example (actual : List String) (h : RequiredPresent schema25 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema25]
  · rfl
example (actual : List String) (h : RequiredPresent schema25 actual) : "width" ∈ actual := by
  apply h { name := "width", presence := .required, ty := .integer }
  · simp [schema25]
  · rfl
example (actual : List String) (h : RequiredPresent schema25 actual) : "height" ∈ actual := by
  apply h { name := "height", presence := .required, ty := .integer }
  · simp [schema25]
  · rfl
example (actual : List String) (h : RequiredPresent schema25 actual) : "duration" ∈ actual := by
  apply h { name := "duration", presence := .required, ty := .integer }
  · simp [schema25]
  · rfl

-- object Story
def schema26 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema26 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema26]
  · rfl
example (actual : List String) (h : RequiredPresent schema26 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema26]
  · rfl

-- object VideoQuality
def schema27 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "width", presence := .required, ty := .integer },
  { name := "height", presence := .required, ty := .integer },
  { name := "codec", presence := .required, ty := .str },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema27 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema27]
  · rfl
example (actual : List String) (h : RequiredPresent schema27 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema27]
  · rfl
example (actual : List String) (h : RequiredPresent schema27 actual) : "width" ∈ actual := by
  apply h { name := "width", presence := .required, ty := .integer }
  · simp [schema27]
  · rfl
example (actual : List String) (h : RequiredPresent schema27 actual) : "height" ∈ actual := by
  apply h { name := "height", presence := .required, ty := .integer }
  · simp [schema27]
  · rfl
example (actual : List String) (h : RequiredPresent schema27 actual) : "codec" ∈ actual := by
  apply h { name := "codec", presence := .required, ty := .str }
  · simp [schema27]
  · rfl

-- object Video
def schema28 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "width", presence := .required, ty := .integer },
  { name := "height", presence := .required, ty := .integer },
  { name := "duration", presence := .required, ty := .integer },
  { name := "thumbnail", presence := .optional, ty := (.reference "PhotoSize") },
  { name := "cover", presence := .optional, ty := (.array (.reference "PhotoSize")) },
  { name := "start_timestamp", presence := .optional, ty := .integer },
  { name := "qualities", presence := .optional, ty := (.array (.reference "VideoQuality")) },
  { name := "file_name", presence := .optional, ty := .str },
  { name := "mime_type", presence := .optional, ty := .str },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema28 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema28]
  · rfl
example (actual : List String) (h : RequiredPresent schema28 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema28]
  · rfl
example (actual : List String) (h : RequiredPresent schema28 actual) : "width" ∈ actual := by
  apply h { name := "width", presence := .required, ty := .integer }
  · simp [schema28]
  · rfl
example (actual : List String) (h : RequiredPresent schema28 actual) : "height" ∈ actual := by
  apply h { name := "height", presence := .required, ty := .integer }
  · simp [schema28]
  · rfl
example (actual : List String) (h : RequiredPresent schema28 actual) : "duration" ∈ actual := by
  apply h { name := "duration", presence := .required, ty := .integer }
  · simp [schema28]
  · rfl

-- object VideoNote
def schema29 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "length", presence := .required, ty := .integer },
  { name := "duration", presence := .required, ty := .integer },
  { name := "thumbnail", presence := .optional, ty := (.reference "PhotoSize") },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema29 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema29]
  · rfl
example (actual : List String) (h : RequiredPresent schema29 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema29]
  · rfl
example (actual : List String) (h : RequiredPresent schema29 actual) : "length" ∈ actual := by
  apply h { name := "length", presence := .required, ty := .integer }
  · simp [schema29]
  · rfl
example (actual : List String) (h : RequiredPresent schema29 actual) : "duration" ∈ actual := by
  apply h { name := "duration", presence := .required, ty := .integer }
  · simp [schema29]
  · rfl

-- object Voice
def schema30 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "duration", presence := .required, ty := .integer },
  { name := "mime_type", presence := .optional, ty := .str },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema30 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema30]
  · rfl
example (actual : List String) (h : RequiredPresent schema30 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema30]
  · rfl
example (actual : List String) (h : RequiredPresent schema30 actual) : "duration" ∈ actual := by
  apply h { name := "duration", presence := .required, ty := .integer }
  · simp [schema30]
  · rfl

-- object Widget
def schema31 : List Field := [
  { name := "id", presence := .optional, ty := .str },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "html", presence := .required, ty := .str },
  { name := "public_data", presence := .optional, ty := .str },
  { name := "chat_data", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema31 actual) : "html" ∈ actual := by
  apply h { name := "html", presence := .required, ty := .str }
  · simp [schema31]
  · rfl

-- object PaidMediaInfo
def schema32 : List Field := [
  { name := "star_count", presence := .required, ty := .integer },
  { name := "paid_media", presence := .required, ty := (.array (.reference "PaidMedia")) }
]
example (actual : List String) (h : RequiredPresent schema32 actual) : "star_count" ∈ actual := by
  apply h { name := "star_count", presence := .required, ty := .integer }
  · simp [schema32]
  · rfl
example (actual : List String) (h : RequiredPresent schema32 actual) : "paid_media" ∈ actual := by
  apply h { name := "paid_media", presence := .required, ty := (.array (.reference "PaidMedia")) }
  · simp [schema32]
  · rfl

-- object PaidMediaLivePhoto
def schema33 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "live_photo", presence := .required, ty := (.reference "LivePhoto") }
]
example (actual : List String) (h : RequiredPresent schema33 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema33]
  · rfl
example (actual : List String) (h : RequiredPresent schema33 actual) : "live_photo" ∈ actual := by
  apply h { name := "live_photo", presence := .required, ty := (.reference "LivePhoto") }
  · simp [schema33]
  · rfl

-- object PaidMediaPhoto
def schema34 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := (.array (.reference "PhotoSize")) }
]
example (actual : List String) (h : RequiredPresent schema34 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema34]
  · rfl
example (actual : List String) (h : RequiredPresent schema34 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.array (.reference "PhotoSize")) }
  · simp [schema34]
  · rfl

-- object PaidMediaPreview
def schema35 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "duration", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema35 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema35]
  · rfl

-- object PaidMediaVideo
def schema36 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "video", presence := .required, ty := (.reference "Video") }
]
example (actual : List String) (h : RequiredPresent schema36 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema36]
  · rfl
example (actual : List String) (h : RequiredPresent schema36 actual) : "video" ∈ actual := by
  apply h { name := "video", presence := .required, ty := (.reference "Video") }
  · simp [schema36]
  · rfl

-- object Contact
def schema37 : List Field := [
  { name := "phone_number", presence := .required, ty := .str },
  { name := "first_name", presence := .required, ty := .str },
  { name := "last_name", presence := .optional, ty := .str },
  { name := "user_id", presence := .optional, ty := .integer },
  { name := "vcard", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema37 actual) : "phone_number" ∈ actual := by
  apply h { name := "phone_number", presence := .required, ty := .str }
  · simp [schema37]
  · rfl
example (actual : List String) (h : RequiredPresent schema37 actual) : "first_name" ∈ actual := by
  apply h { name := "first_name", presence := .required, ty := .str }
  · simp [schema37]
  · rfl

-- object Dice
def schema38 : List Field := [
  { name := "emoji", presence := .required, ty := .str },
  { name := "value", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema38 actual) : "emoji" ∈ actual := by
  apply h { name := "emoji", presence := .required, ty := .str }
  · simp [schema38]
  · rfl
example (actual : List String) (h : RequiredPresent schema38 actual) : "value" ∈ actual := by
  apply h { name := "value", presence := .required, ty := .integer }
  · simp [schema38]
  · rfl

-- object Link
def schema39 : List Field := [
  { name := "url", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema39 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema39]
  · rfl

-- object PollMedia
def schema40 : List Field := [
  { name := "animation", presence := .optional, ty := (.reference "Animation") },
  { name := "audio", presence := .optional, ty := (.reference "Audio") },
  { name := "document", presence := .optional, ty := (.reference "Document") },
  { name := "link", presence := .optional, ty := (.reference "Link") },
  { name := "live_photo", presence := .optional, ty := (.reference "LivePhoto") },
  { name := "location", presence := .optional, ty := (.reference "Location") },
  { name := "photo", presence := .optional, ty := (.array (.reference "PhotoSize")) },
  { name := "sticker", presence := .optional, ty := (.reference "Sticker") },
  { name := "venue", presence := .optional, ty := (.reference "Venue") },
  { name := "video", presence := .optional, ty := (.reference "Video") }
]

-- object PollOption
def schema41 : List Field := [
  { name := "persistent_id", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := .str },
  { name := "text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "media", presence := .optional, ty := (.reference "PollMedia") },
  { name := "voter_count", presence := .required, ty := .integer },
  { name := "added_by_user", presence := .optional, ty := (.reference "User") },
  { name := "added_by_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "addition_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema41 actual) : "persistent_id" ∈ actual := by
  apply h { name := "persistent_id", presence := .required, ty := .str }
  · simp [schema41]
  · rfl
example (actual : List String) (h : RequiredPresent schema41 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema41]
  · rfl
example (actual : List String) (h : RequiredPresent schema41 actual) : "voter_count" ∈ actual := by
  apply h { name := "voter_count", presence := .required, ty := .integer }
  · simp [schema41]
  · rfl

-- object InputPollOption
def schema42 : List Field := [
  { name := "text", presence := .required, ty := .str },
  { name := "text_parse_mode", presence := .optional, ty := .str },
  { name := "text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "media", presence := .optional, ty := (.reference "InputPollOptionMedia") }
]
example (actual : List String) (h : RequiredPresent schema42 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema42]
  · rfl

-- object PollAnswer
def schema43 : List Field := [
  { name := "poll_id", presence := .required, ty := .str },
  { name := "voter_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "user", presence := .optional, ty := (.reference "User") },
  { name := "option_ids", presence := .required, ty := (.array .integer) },
  { name := "option_persistent_ids", presence := .required, ty := (.array .str) }
]
example (actual : List String) (h : RequiredPresent schema43 actual) : "poll_id" ∈ actual := by
  apply h { name := "poll_id", presence := .required, ty := .str }
  · simp [schema43]
  · rfl
example (actual : List String) (h : RequiredPresent schema43 actual) : "option_ids" ∈ actual := by
  apply h { name := "option_ids", presence := .required, ty := (.array .integer) }
  · simp [schema43]
  · rfl
example (actual : List String) (h : RequiredPresent schema43 actual) : "option_persistent_ids" ∈ actual := by
  apply h { name := "option_persistent_ids", presence := .required, ty := (.array .str) }
  · simp [schema43]
  · rfl

-- object Poll
def schema44 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "question", presence := .required, ty := .str },
  { name := "question_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "options", presence := .required, ty := (.array (.reference "PollOption")) },
  { name := "total_voter_count", presence := .required, ty := .integer },
  { name := "is_closed", presence := .required, ty := .bool },
  { name := "is_anonymous", presence := .required, ty := .bool },
  { name := "type", presence := .required, ty := .str },
  { name := "allows_multiple_answers", presence := .required, ty := .bool },
  { name := "allows_revoting", presence := .required, ty := .bool },
  { name := "members_only", presence := .required, ty := .bool },
  { name := "country_codes", presence := .optional, ty := (.array .str) },
  { name := "correct_option_ids", presence := .optional, ty := (.array .integer) },
  { name := "explanation", presence := .optional, ty := .str },
  { name := "explanation_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "explanation_media", presence := .optional, ty := (.reference "PollMedia") },
  { name := "open_period", presence := .optional, ty := .integer },
  { name := "close_date", presence := .optional, ty := .integer },
  { name := "description", presence := .optional, ty := .str },
  { name := "description_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "media", presence := .optional, ty := (.reference "PollMedia") }
]
example (actual : List String) (h : RequiredPresent schema44 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "question" ∈ actual := by
  apply h { name := "question", presence := .required, ty := .str }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "options" ∈ actual := by
  apply h { name := "options", presence := .required, ty := (.array (.reference "PollOption")) }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "total_voter_count" ∈ actual := by
  apply h { name := "total_voter_count", presence := .required, ty := .integer }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "is_closed" ∈ actual := by
  apply h { name := "is_closed", presence := .required, ty := .bool }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "is_anonymous" ∈ actual := by
  apply h { name := "is_anonymous", presence := .required, ty := .bool }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "allows_multiple_answers" ∈ actual := by
  apply h { name := "allows_multiple_answers", presence := .required, ty := .bool }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "allows_revoting" ∈ actual := by
  apply h { name := "allows_revoting", presence := .required, ty := .bool }
  · simp [schema44]
  · rfl
example (actual : List String) (h : RequiredPresent schema44 actual) : "members_only" ∈ actual := by
  apply h { name := "members_only", presence := .required, ty := .bool }
  · simp [schema44]
  · rfl

-- object ChecklistTask
def schema45 : List Field := [
  { name := "id", presence := .required, ty := .integer },
  { name := "text", presence := .required, ty := .str },
  { name := "text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "completed_by_user", presence := .optional, ty := (.reference "User") },
  { name := "completed_by_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "completion_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema45 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema45]
  · rfl
example (actual : List String) (h : RequiredPresent schema45 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema45]
  · rfl

-- object Checklist
def schema46 : List Field := [
  { name := "title", presence := .required, ty := .str },
  { name := "title_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "tasks", presence := .required, ty := (.array (.reference "ChecklistTask")) },
  { name := "others_can_add_tasks", presence := .optional, ty := .trueOnly },
  { name := "others_can_mark_tasks_as_done", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema46 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema46]
  · rfl
example (actual : List String) (h : RequiredPresent schema46 actual) : "tasks" ∈ actual := by
  apply h { name := "tasks", presence := .required, ty := (.array (.reference "ChecklistTask")) }
  · simp [schema46]
  · rfl

-- object InputChecklistTask
def schema47 : List Field := [
  { name := "id", presence := .required, ty := .integer },
  { name := "text", presence := .required, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) }
]
example (actual : List String) (h : RequiredPresent schema47 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema47]
  · rfl
example (actual : List String) (h : RequiredPresent schema47 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema47]
  · rfl

-- object InputChecklist
def schema48 : List Field := [
  { name := "title", presence := .required, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "title_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "tasks", presence := .required, ty := (.array (.reference "InputChecklistTask")) },
  { name := "others_can_add_tasks", presence := .optional, ty := .bool },
  { name := "others_can_mark_tasks_as_done", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema48 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema48]
  · rfl
example (actual : List String) (h : RequiredPresent schema48 actual) : "tasks" ∈ actual := by
  apply h { name := "tasks", presence := .required, ty := (.array (.reference "InputChecklistTask")) }
  · simp [schema48]
  · rfl

-- object Location
def schema49 : List Field := [
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "horizontal_accuracy", presence := .optional, ty := .number },
  { name := "live_period", presence := .optional, ty := .integer },
  { name := "heading", presence := .optional, ty := .integer },
  { name := "proximity_alert_radius", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema49 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema49]
  · rfl
example (actual : List String) (h : RequiredPresent schema49 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema49]
  · rfl

-- object Venue
def schema50 : List Field := [
  { name := "location", presence := .required, ty := (.reference "Location") },
  { name := "title", presence := .required, ty := .str },
  { name := "address", presence := .required, ty := .str },
  { name := "foursquare_id", presence := .optional, ty := .str },
  { name := "foursquare_type", presence := .optional, ty := .str },
  { name := "google_place_id", presence := .optional, ty := .str },
  { name := "google_place_type", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema50 actual) : "location" ∈ actual := by
  apply h { name := "location", presence := .required, ty := (.reference "Location") }
  · simp [schema50]
  · rfl
example (actual : List String) (h : RequiredPresent schema50 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema50]
  · rfl
example (actual : List String) (h : RequiredPresent schema50 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema50]
  · rfl

-- object WebAppData
def schema51 : List Field := [
  { name := "data", presence := .required, ty := .str },
  { name := "button_text", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema51 actual) : "data" ∈ actual := by
  apply h { name := "data", presence := .required, ty := .str }
  · simp [schema51]
  · rfl
example (actual : List String) (h : RequiredPresent schema51 actual) : "button_text" ∈ actual := by
  apply h { name := "button_text", presence := .required, ty := .str }
  · simp [schema51]
  · rfl

-- object ProximityAlertTriggered
def schema52 : List Field := [
  { name := "traveler", presence := .required, ty := (.reference "User") },
  { name := "watcher", presence := .required, ty := (.reference "User") },
  { name := "distance", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema52 actual) : "traveler" ∈ actual := by
  apply h { name := "traveler", presence := .required, ty := (.reference "User") }
  · simp [schema52]
  · rfl
example (actual : List String) (h : RequiredPresent schema52 actual) : "watcher" ∈ actual := by
  apply h { name := "watcher", presence := .required, ty := (.reference "User") }
  · simp [schema52]
  · rfl
example (actual : List String) (h : RequiredPresent schema52 actual) : "distance" ∈ actual := by
  apply h { name := "distance", presence := .required, ty := .integer }
  · simp [schema52]
  · rfl

-- object MessageAutoDeleteTimerChanged
def schema53 : List Field := [
  { name := "message_auto_delete_time", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema53 actual) : "message_auto_delete_time" ∈ actual := by
  apply h { name := "message_auto_delete_time", presence := .required, ty := .integer }
  · simp [schema53]
  · rfl

-- object ManagedBotCreated
def schema54 : List Field := [
  { name := "bot", presence := .required, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema54 actual) : "bot" ∈ actual := by
  apply h { name := "bot", presence := .required, ty := (.reference "User") }
  · simp [schema54]
  · rfl

-- object ManagedBotUpdated
def schema55 : List Field := [
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "bot", presence := .required, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema55 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema55]
  · rfl
example (actual : List String) (h : RequiredPresent schema55 actual) : "bot" ∈ actual := by
  apply h { name := "bot", presence := .required, ty := (.reference "User") }
  · simp [schema55]
  · rfl

-- object BotSubscriptionUpdated
def schema56 : List Field := [
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "invoice_payload", presence := .required, ty := .str },
  { name := "state", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema56 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema56]
  · rfl
example (actual : List String) (h : RequiredPresent schema56 actual) : "invoice_payload" ∈ actual := by
  apply h { name := "invoice_payload", presence := .required, ty := .str }
  · simp [schema56]
  · rfl
example (actual : List String) (h : RequiredPresent schema56 actual) : "state" ∈ actual := by
  apply h { name := "state", presence := .required, ty := .str }
  · simp [schema56]
  · rfl

-- object MessageGenerationStopped
def schema57 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "draft_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema57 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema57]
  · rfl
example (actual : List String) (h : RequiredPresent schema57 actual) : "draft_id" ∈ actual := by
  apply h { name := "draft_id", presence := .required, ty := .integer }
  · simp [schema57]
  · rfl

-- object PollOptionAdded
def schema58 : List Field := [
  { name := "poll_message", presence := .optional, ty := (.reference "MaybeInaccessibleMessage") },
  { name := "option_persistent_id", presence := .required, ty := .str },
  { name := "option_text", presence := .required, ty := .str },
  { name := "option_text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) }
]
example (actual : List String) (h : RequiredPresent schema58 actual) : "option_persistent_id" ∈ actual := by
  apply h { name := "option_persistent_id", presence := .required, ty := .str }
  · simp [schema58]
  · rfl
example (actual : List String) (h : RequiredPresent schema58 actual) : "option_text" ∈ actual := by
  apply h { name := "option_text", presence := .required, ty := .str }
  · simp [schema58]
  · rfl

-- object PollOptionDeleted
def schema59 : List Field := [
  { name := "poll_message", presence := .optional, ty := (.reference "MaybeInaccessibleMessage") },
  { name := "option_persistent_id", presence := .required, ty := .str },
  { name := "option_text", presence := .required, ty := .str },
  { name := "option_text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) }
]
example (actual : List String) (h : RequiredPresent schema59 actual) : "option_persistent_id" ∈ actual := by
  apply h { name := "option_persistent_id", presence := .required, ty := .str }
  · simp [schema59]
  · rfl
example (actual : List String) (h : RequiredPresent schema59 actual) : "option_text" ∈ actual := by
  apply h { name := "option_text", presence := .required, ty := .str }
  · simp [schema59]
  · rfl

-- object ChatBoostAdded
def schema60 : List Field := [
  { name := "boost_count", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema60 actual) : "boost_count" ∈ actual := by
  apply h { name := "boost_count", presence := .required, ty := .integer }
  · simp [schema60]
  · rfl

-- object BackgroundFillSolid
def schema61 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "color", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema61 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema61]
  · rfl
example (actual : List String) (h : RequiredPresent schema61 actual) : "color" ∈ actual := by
  apply h { name := "color", presence := .required, ty := .integer }
  · simp [schema61]
  · rfl

-- object BackgroundFillGradient
def schema62 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "top_color", presence := .required, ty := .integer },
  { name := "bottom_color", presence := .required, ty := .integer },
  { name := "rotation_angle", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema62 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema62]
  · rfl
example (actual : List String) (h : RequiredPresent schema62 actual) : "top_color" ∈ actual := by
  apply h { name := "top_color", presence := .required, ty := .integer }
  · simp [schema62]
  · rfl
example (actual : List String) (h : RequiredPresent schema62 actual) : "bottom_color" ∈ actual := by
  apply h { name := "bottom_color", presence := .required, ty := .integer }
  · simp [schema62]
  · rfl
example (actual : List String) (h : RequiredPresent schema62 actual) : "rotation_angle" ∈ actual := by
  apply h { name := "rotation_angle", presence := .required, ty := .integer }
  · simp [schema62]
  · rfl

-- object BackgroundFillFreeformGradient
def schema63 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "colors", presence := .required, ty := (.array .integer) }
]
example (actual : List String) (h : RequiredPresent schema63 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema63]
  · rfl
example (actual : List String) (h : RequiredPresent schema63 actual) : "colors" ∈ actual := by
  apply h { name := "colors", presence := .required, ty := (.array .integer) }
  · simp [schema63]
  · rfl

-- object BackgroundTypeFill
def schema64 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "fill", presence := .required, ty := (.reference "BackgroundFill") },
  { name := "dark_theme_dimming", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema64 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema64]
  · rfl
example (actual : List String) (h : RequiredPresent schema64 actual) : "fill" ∈ actual := by
  apply h { name := "fill", presence := .required, ty := (.reference "BackgroundFill") }
  · simp [schema64]
  · rfl
example (actual : List String) (h : RequiredPresent schema64 actual) : "dark_theme_dimming" ∈ actual := by
  apply h { name := "dark_theme_dimming", presence := .required, ty := .integer }
  · simp [schema64]
  · rfl

-- object BackgroundTypeWallpaper
def schema65 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "document", presence := .required, ty := (.reference "Document") },
  { name := "dark_theme_dimming", presence := .required, ty := .integer },
  { name := "is_blurred", presence := .optional, ty := .trueOnly },
  { name := "is_moving", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema65 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema65]
  · rfl
example (actual : List String) (h : RequiredPresent schema65 actual) : "document" ∈ actual := by
  apply h { name := "document", presence := .required, ty := (.reference "Document") }
  · simp [schema65]
  · rfl
example (actual : List String) (h : RequiredPresent schema65 actual) : "dark_theme_dimming" ∈ actual := by
  apply h { name := "dark_theme_dimming", presence := .required, ty := .integer }
  · simp [schema65]
  · rfl

-- object BackgroundTypePattern
def schema66 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "document", presence := .required, ty := (.reference "Document") },
  { name := "fill", presence := .required, ty := (.reference "BackgroundFill") },
  { name := "intensity", presence := .required, ty := .integer },
  { name := "is_inverted", presence := .optional, ty := .trueOnly },
  { name := "is_moving", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema66 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema66]
  · rfl
example (actual : List String) (h : RequiredPresent schema66 actual) : "document" ∈ actual := by
  apply h { name := "document", presence := .required, ty := (.reference "Document") }
  · simp [schema66]
  · rfl
example (actual : List String) (h : RequiredPresent schema66 actual) : "fill" ∈ actual := by
  apply h { name := "fill", presence := .required, ty := (.reference "BackgroundFill") }
  · simp [schema66]
  · rfl
example (actual : List String) (h : RequiredPresent schema66 actual) : "intensity" ∈ actual := by
  apply h { name := "intensity", presence := .required, ty := .integer }
  · simp [schema66]
  · rfl

-- object BackgroundTypeChatTheme
def schema67 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "theme_name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema67 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema67]
  · rfl
example (actual : List String) (h : RequiredPresent schema67 actual) : "theme_name" ∈ actual := by
  apply h { name := "theme_name", presence := .required, ty := .str }
  · simp [schema67]
  · rfl

-- object ChatBackground
def schema68 : List Field := [
  { name := "type", presence := .required, ty := (.reference "BackgroundType") }
]
example (actual : List String) (h : RequiredPresent schema68 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := (.reference "BackgroundType") }
  · simp [schema68]
  · rfl

-- object ChecklistTasksDone
def schema69 : List Field := [
  { name := "checklist_message", presence := .optional, ty := (.reference "Message") },
  { name := "marked_as_done_task_ids", presence := .optional, ty := (.array .integer) },
  { name := "marked_as_not_done_task_ids", presence := .optional, ty := (.array .integer) }
]

-- object ChecklistTasksAdded
def schema70 : List Field := [
  { name := "checklist_message", presence := .optional, ty := (.reference "Message") },
  { name := "tasks", presence := .required, ty := (.array (.reference "ChecklistTask")) }
]
example (actual : List String) (h : RequiredPresent schema70 actual) : "tasks" ∈ actual := by
  apply h { name := "tasks", presence := .required, ty := (.array (.reference "ChecklistTask")) }
  · simp [schema70]
  · rfl

-- object CommunityChatAdded
def schema71 : List Field := [
  { name := "community", presence := .required, ty := (.reference "Community") }
]
example (actual : List String) (h : RequiredPresent schema71 actual) : "community" ∈ actual := by
  apply h { name := "community", presence := .required, ty := (.reference "Community") }
  · simp [schema71]
  · rfl

-- object CommunityChatJoined
def schema72 : List Field := [
  { name := "community", presence := .required, ty := (.reference "Community") }
]
example (actual : List String) (h : RequiredPresent schema72 actual) : "community" ∈ actual := by
  apply h { name := "community", presence := .required, ty := (.reference "Community") }
  · simp [schema72]
  · rfl

-- object ForumTopicCreated
def schema73 : List Field := [
  { name := "name", presence := .required, ty := .str },
  { name := "icon_color", presence := .required, ty := .integer },
  { name := "icon_custom_emoji_id", presence := .optional, ty := .str },
  { name := "is_name_implicit", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema73 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema73]
  · rfl
example (actual : List String) (h : RequiredPresent schema73 actual) : "icon_color" ∈ actual := by
  apply h { name := "icon_color", presence := .required, ty := .integer }
  · simp [schema73]
  · rfl

-- object ForumTopicEdited
def schema74 : List Field := [
  { name := "name", presence := .optional, ty := .str },
  { name := "icon_custom_emoji_id", presence := .optional, ty := .str }
]

-- object SharedUser
def schema75 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "first_name", presence := .optional, ty := .str },
  { name := "last_name", presence := .optional, ty := .str },
  { name := "username", presence := .optional, ty := .str },
  { name := "photo", presence := .optional, ty := (.array (.reference "PhotoSize")) }
]
example (actual : List String) (h : RequiredPresent schema75 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema75]
  · rfl

-- object UsersShared
def schema76 : List Field := [
  { name := "request_id", presence := .required, ty := .integer },
  { name := "users", presence := .required, ty := (.array (.reference "SharedUser")) }
]
example (actual : List String) (h : RequiredPresent schema76 actual) : "request_id" ∈ actual := by
  apply h { name := "request_id", presence := .required, ty := .integer }
  · simp [schema76]
  · rfl
example (actual : List String) (h : RequiredPresent schema76 actual) : "users" ∈ actual := by
  apply h { name := "users", presence := .required, ty := (.array (.reference "SharedUser")) }
  · simp [schema76]
  · rfl

-- object ChatShared
def schema77 : List Field := [
  { name := "request_id", presence := .required, ty := .integer },
  { name := "chat_id", presence := .required, ty := .integer },
  { name := "title", presence := .optional, ty := .str },
  { name := "username", presence := .optional, ty := .str },
  { name := "photo", presence := .optional, ty := (.array (.reference "PhotoSize")) }
]
example (actual : List String) (h : RequiredPresent schema77 actual) : "request_id" ∈ actual := by
  apply h { name := "request_id", presence := .required, ty := .integer }
  · simp [schema77]
  · rfl
example (actual : List String) (h : RequiredPresent schema77 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := .integer }
  · simp [schema77]
  · rfl

-- object WriteAccessAllowed
def schema78 : List Field := [
  { name := "from_request", presence := .optional, ty := .bool },
  { name := "web_app_name", presence := .optional, ty := .str },
  { name := "from_attachment_menu", presence := .optional, ty := .bool },
  { name := "inviter", presence := .optional, ty := (.reference "User") }
]

-- object VideoChatScheduled
def schema79 : List Field := [
  { name := "start_date", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema79 actual) : "start_date" ∈ actual := by
  apply h { name := "start_date", presence := .required, ty := .integer }
  · simp [schema79]
  · rfl

-- object VideoChatEnded
def schema80 : List Field := [
  { name := "duration", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema80 actual) : "duration" ∈ actual := by
  apply h { name := "duration", presence := .required, ty := .integer }
  · simp [schema80]
  · rfl

-- object VideoChatParticipantsInvited
def schema81 : List Field := [
  { name := "users", presence := .required, ty := (.array (.reference "User")) }
]
example (actual : List String) (h : RequiredPresent schema81 actual) : "users" ∈ actual := by
  apply h { name := "users", presence := .required, ty := (.array (.reference "User")) }
  · simp [schema81]
  · rfl

-- object PaidMessagePriceChanged
def schema82 : List Field := [
  { name := "paid_message_star_count", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema82 actual) : "paid_message_star_count" ∈ actual := by
  apply h { name := "paid_message_star_count", presence := .required, ty := .integer }
  · simp [schema82]
  · rfl

-- object DirectMessagePriceChanged
def schema83 : List Field := [
  { name := "are_direct_messages_enabled", presence := .required, ty := .bool },
  { name := "direct_message_star_count", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema83 actual) : "are_direct_messages_enabled" ∈ actual := by
  apply h { name := "are_direct_messages_enabled", presence := .required, ty := .bool }
  · simp [schema83]
  · rfl

-- object SuggestedPostApproved
def schema84 : List Field := [
  { name := "suggested_post_message", presence := .optional, ty := (.reference "Message") },
  { name := "price", presence := .optional, ty := (.reference "SuggestedPostPrice") },
  { name := "send_date", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema84 actual) : "send_date" ∈ actual := by
  apply h { name := "send_date", presence := .required, ty := .integer }
  · simp [schema84]
  · rfl

-- object SuggestedPostApprovalFailed
def schema85 : List Field := [
  { name := "suggested_post_message", presence := .optional, ty := (.reference "Message") },
  { name := "price", presence := .required, ty := (.reference "SuggestedPostPrice") }
]
example (actual : List String) (h : RequiredPresent schema85 actual) : "price" ∈ actual := by
  apply h { name := "price", presence := .required, ty := (.reference "SuggestedPostPrice") }
  · simp [schema85]
  · rfl

-- object SuggestedPostDeclined
def schema86 : List Field := [
  { name := "suggested_post_message", presence := .optional, ty := (.reference "Message") },
  { name := "comment", presence := .optional, ty := .str }
]

-- object SuggestedPostPaid
def schema87 : List Field := [
  { name := "suggested_post_message", presence := .optional, ty := (.reference "Message") },
  { name := "currency", presence := .required, ty := .str },
  { name := "amount", presence := .optional, ty := .integer },
  { name := "star_amount", presence := .optional, ty := (.reference "StarAmount") }
]
example (actual : List String) (h : RequiredPresent schema87 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema87]
  · rfl

-- object SuggestedPostRefunded
def schema88 : List Field := [
  { name := "suggested_post_message", presence := .optional, ty := (.reference "Message") },
  { name := "reason", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema88 actual) : "reason" ∈ actual := by
  apply h { name := "reason", presence := .required, ty := .str }
  · simp [schema88]
  · rfl

-- object TonWalletTransfer
def schema89 : List Field := [
  { name := "transaction_id", presence := .required, ty := .str },
  { name := "peer_address", presence := .required, ty := .str },
  { name := "amount", presence := .required, ty := .str },
  { name := "comment", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema89 actual) : "transaction_id" ∈ actual := by
  apply h { name := "transaction_id", presence := .required, ty := .str }
  · simp [schema89]
  · rfl
example (actual : List String) (h : RequiredPresent schema89 actual) : "peer_address" ∈ actual := by
  apply h { name := "peer_address", presence := .required, ty := .str }
  · simp [schema89]
  · rfl
example (actual : List String) (h : RequiredPresent schema89 actual) : "amount" ∈ actual := by
  apply h { name := "amount", presence := .required, ty := .str }
  · simp [schema89]
  · rfl

-- object GiveawayCreated
def schema90 : List Field := [
  { name := "prize_star_count", presence := .optional, ty := .integer }
]

-- object Giveaway
def schema91 : List Field := [
  { name := "chats", presence := .required, ty := (.array (.reference "Chat")) },
  { name := "winners_selection_date", presence := .required, ty := .integer },
  { name := "winner_count", presence := .required, ty := .integer },
  { name := "only_new_members", presence := .optional, ty := .trueOnly },
  { name := "has_public_winners", presence := .optional, ty := .trueOnly },
  { name := "prize_description", presence := .optional, ty := .str },
  { name := "country_codes", presence := .optional, ty := (.array .str) },
  { name := "prize_star_count", presence := .optional, ty := .integer },
  { name := "premium_subscription_month_count", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema91 actual) : "chats" ∈ actual := by
  apply h { name := "chats", presence := .required, ty := (.array (.reference "Chat")) }
  · simp [schema91]
  · rfl
example (actual : List String) (h : RequiredPresent schema91 actual) : "winners_selection_date" ∈ actual := by
  apply h { name := "winners_selection_date", presence := .required, ty := .integer }
  · simp [schema91]
  · rfl
example (actual : List String) (h : RequiredPresent schema91 actual) : "winner_count" ∈ actual := by
  apply h { name := "winner_count", presence := .required, ty := .integer }
  · simp [schema91]
  · rfl

-- object GiveawayWinners
def schema92 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "giveaway_message_id", presence := .required, ty := .integer },
  { name := "winners_selection_date", presence := .required, ty := .integer },
  { name := "winner_count", presence := .required, ty := .integer },
  { name := "winners", presence := .required, ty := (.array (.reference "User")) },
  { name := "additional_chat_count", presence := .optional, ty := .integer },
  { name := "prize_star_count", presence := .optional, ty := .integer },
  { name := "premium_subscription_month_count", presence := .optional, ty := .integer },
  { name := "unclaimed_prize_count", presence := .optional, ty := .integer },
  { name := "only_new_members", presence := .optional, ty := .trueOnly },
  { name := "was_refunded", presence := .optional, ty := .trueOnly },
  { name := "prize_description", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema92 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema92]
  · rfl
example (actual : List String) (h : RequiredPresent schema92 actual) : "giveaway_message_id" ∈ actual := by
  apply h { name := "giveaway_message_id", presence := .required, ty := .integer }
  · simp [schema92]
  · rfl
example (actual : List String) (h : RequiredPresent schema92 actual) : "winners_selection_date" ∈ actual := by
  apply h { name := "winners_selection_date", presence := .required, ty := .integer }
  · simp [schema92]
  · rfl
example (actual : List String) (h : RequiredPresent schema92 actual) : "winner_count" ∈ actual := by
  apply h { name := "winner_count", presence := .required, ty := .integer }
  · simp [schema92]
  · rfl
example (actual : List String) (h : RequiredPresent schema92 actual) : "winners" ∈ actual := by
  apply h { name := "winners", presence := .required, ty := (.array (.reference "User")) }
  · simp [schema92]
  · rfl

-- object GiveawayCompleted
def schema93 : List Field := [
  { name := "winner_count", presence := .required, ty := .integer },
  { name := "unclaimed_prize_count", presence := .optional, ty := .integer },
  { name := "giveaway_message", presence := .optional, ty := (.reference "Message") },
  { name := "is_star_giveaway", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema93 actual) : "winner_count" ∈ actual := by
  apply h { name := "winner_count", presence := .required, ty := .integer }
  · simp [schema93]
  · rfl

-- object LinkPreviewOptions
def schema94 : List Field := [
  { name := "is_disabled", presence := .optional, ty := .bool },
  { name := "url", presence := .optional, ty := .str },
  { name := "prefer_small_media", presence := .optional, ty := .bool },
  { name := "prefer_large_media", presence := .optional, ty := .bool },
  { name := "show_above_text", presence := .optional, ty := .bool }
]

-- object SuggestedPostPrice
def schema95 : List Field := [
  { name := "currency", presence := .required, ty := .str },
  { name := "amount", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema95 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema95]
  · rfl
example (actual : List String) (h : RequiredPresent schema95 actual) : "amount" ∈ actual := by
  apply h { name := "amount", presence := .required, ty := .integer }
  · simp [schema95]
  · rfl

-- object SuggestedPostInfo
def schema96 : List Field := [
  { name := "state", presence := .required, ty := .str },
  { name := "price", presence := .optional, ty := (.reference "SuggestedPostPrice") },
  { name := "send_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema96 actual) : "state" ∈ actual := by
  apply h { name := "state", presence := .required, ty := .str }
  · simp [schema96]
  · rfl

-- object SuggestedPostParameters
def schema97 : List Field := [
  { name := "price", presence := .optional, ty := (.reference "SuggestedPostPrice") },
  { name := "send_date", presence := .optional, ty := .integer }
]

-- object DirectMessagesTopic
def schema98 : List Field := [
  { name := "topic_id", presence := .required, ty := .integer },
  { name := "user", presence := .optional, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema98 actual) : "topic_id" ∈ actual := by
  apply h { name := "topic_id", presence := .required, ty := .integer }
  · simp [schema98]
  · rfl

-- object UserProfilePhotos
def schema99 : List Field := [
  { name := "total_count", presence := .required, ty := .integer },
  { name := "photos", presence := .required, ty := (.array (.array (.reference "PhotoSize"))) }
]
example (actual : List String) (h : RequiredPresent schema99 actual) : "total_count" ∈ actual := by
  apply h { name := "total_count", presence := .required, ty := .integer }
  · simp [schema99]
  · rfl
example (actual : List String) (h : RequiredPresent schema99 actual) : "photos" ∈ actual := by
  apply h { name := "photos", presence := .required, ty := (.array (.array (.reference "PhotoSize"))) }
  · simp [schema99]
  · rfl

-- object UserProfileAudios
def schema100 : List Field := [
  { name := "total_count", presence := .required, ty := .integer },
  { name := "audios", presence := .required, ty := (.array (.reference "Audio")) }
]
example (actual : List String) (h : RequiredPresent schema100 actual) : "total_count" ∈ actual := by
  apply h { name := "total_count", presence := .required, ty := .integer }
  · simp [schema100]
  · rfl
example (actual : List String) (h : RequiredPresent schema100 actual) : "audios" ∈ actual := by
  apply h { name := "audios", presence := .required, ty := (.array (.reference "Audio")) }
  · simp [schema100]
  · rfl

-- object File
def schema101 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "file_size", presence := .optional, ty := .integer },
  { name := "file_path", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema101 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema101]
  · rfl
example (actual : List String) (h : RequiredPresent schema101 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema101]
  · rfl

-- object WebAppInfo
def schema102 : List Field := [
  { name := "url", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema102 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema102]
  · rfl

-- object ReplyKeyboardMarkup
def schema103 : List Field := [
  { name := "keyboard", presence := .required, ty := (.array (.array (.reference "KeyboardButton"))) },
  { name := "is_persistent", presence := .optional, ty := .bool },
  { name := "resize_keyboard", presence := .optional, ty := .bool },
  { name := "one_time_keyboard", presence := .optional, ty := .bool },
  { name := "input_field_placeholder", presence := .optional, ty := .str },
  { name := "selective", presence := .optional, ty := .bool },
  { name := "force_reply", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema103 actual) : "keyboard" ∈ actual := by
  apply h { name := "keyboard", presence := .required, ty := (.array (.array (.reference "KeyboardButton"))) }
  · simp [schema103]
  · rfl

-- object KeyboardButton
def schema104 : List Field := [
  { name := "text", presence := .required, ty := .str },
  { name := "icon_custom_emoji_id", presence := .optional, ty := .str },
  { name := "style", presence := .optional, ty := .str },
  { name := "request_users", presence := .optional, ty := (.reference "KeyboardButtonRequestUsers") },
  { name := "request_chat", presence := .optional, ty := (.reference "KeyboardButtonRequestChat") },
  { name := "request_managed_bot", presence := .optional, ty := (.reference "KeyboardButtonRequestManagedBot") },
  { name := "request_contact", presence := .optional, ty := .bool },
  { name := "request_location", presence := .optional, ty := .bool },
  { name := "request_poll", presence := .optional, ty := (.reference "KeyboardButtonPollType") },
  { name := "web_app", presence := .optional, ty := (.reference "WebAppInfo") }
]
example (actual : List String) (h : RequiredPresent schema104 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema104]
  · rfl

-- object KeyboardButtonRequestUsers
def schema105 : List Field := [
  { name := "request_id", presence := .required, ty := .integer },
  { name := "user_is_bot", presence := .optional, ty := .bool },
  { name := "user_is_premium", presence := .optional, ty := .bool },
  { name := "max_quantity", presence := .optional, ty := .integer },
  { name := "request_name", presence := .optional, ty := .bool },
  { name := "request_username", presence := .optional, ty := .bool },
  { name := "request_photo", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema105 actual) : "request_id" ∈ actual := by
  apply h { name := "request_id", presence := .required, ty := .integer }
  · simp [schema105]
  · rfl

-- object KeyboardButtonRequestChat
def schema106 : List Field := [
  { name := "request_id", presence := .required, ty := .integer },
  { name := "chat_is_channel", presence := .required, ty := .bool },
  { name := "chat_is_forum", presence := .optional, ty := .bool },
  { name := "chat_has_username", presence := .optional, ty := .bool },
  { name := "chat_is_created", presence := .optional, ty := .bool },
  { name := "user_administrator_rights", presence := .optional, ty := (.reference "ChatAdministratorRights") },
  { name := "bot_administrator_rights", presence := .optional, ty := (.reference "ChatAdministratorRights") },
  { name := "bot_is_member", presence := .optional, ty := .bool },
  { name := "request_title", presence := .optional, ty := .bool },
  { name := "request_username", presence := .optional, ty := .bool },
  { name := "request_photo", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema106 actual) : "request_id" ∈ actual := by
  apply h { name := "request_id", presence := .required, ty := .integer }
  · simp [schema106]
  · rfl
example (actual : List String) (h : RequiredPresent schema106 actual) : "chat_is_channel" ∈ actual := by
  apply h { name := "chat_is_channel", presence := .required, ty := .bool }
  · simp [schema106]
  · rfl

-- object KeyboardButtonRequestManagedBot
def schema107 : List Field := [
  { name := "request_id", presence := .required, ty := .integer },
  { name := "suggested_name", presence := .optional, ty := .str },
  { name := "suggested_username", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema107 actual) : "request_id" ∈ actual := by
  apply h { name := "request_id", presence := .required, ty := .integer }
  · simp [schema107]
  · rfl

-- object KeyboardButtonPollType
def schema108 : List Field := [
  { name := "type", presence := .optional, ty := .str }
]

-- object ReplyKeyboardRemove
def schema109 : List Field := [
  { name := "remove_keyboard", presence := .required, ty := .trueOnly },
  { name := "selective", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema109 actual) : "remove_keyboard" ∈ actual := by
  apply h { name := "remove_keyboard", presence := .required, ty := .trueOnly }
  · simp [schema109]
  · rfl

-- object InlineKeyboardMarkup
def schema110 : List Field := [
  { name := "inline_keyboard", presence := .required, ty := (.array (.array (.reference "InlineKeyboardButton"))) },
  { name := "force_reply", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema110 actual) : "inline_keyboard" ∈ actual := by
  apply h { name := "inline_keyboard", presence := .required, ty := (.array (.array (.reference "InlineKeyboardButton"))) }
  · simp [schema110]
  · rfl

-- object InlineKeyboardButton
def schema111 : List Field := [
  { name := "text", presence := .required, ty := .str },
  { name := "icon_custom_emoji_id", presence := .optional, ty := .str },
  { name := "style", presence := .optional, ty := .str },
  { name := "url", presence := .optional, ty := .str },
  { name := "callback_data", presence := .optional, ty := .str },
  { name := "web_app", presence := .optional, ty := (.reference "WebAppInfo") },
  { name := "login_url", presence := .optional, ty := (.reference "LoginUrl") },
  { name := "switch_inline_query", presence := .optional, ty := .str },
  { name := "switch_inline_query_current_chat", presence := .optional, ty := .str },
  { name := "switch_inline_query_chosen_chat", presence := .optional, ty := (.reference "SwitchInlineQueryChosenChat") },
  { name := "copy_text", presence := .optional, ty := (.reference "CopyTextButton") },
  { name := "callback_game", presence := .optional, ty := (.reference "CallbackGame") },
  { name := "pay", presence := .optional, ty := .bool },
  { name := "disabled", presence := .optional, ty := (.reference "DisabledButton") }
]
example (actual : List String) (h : RequiredPresent schema111 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema111]
  · rfl

-- object LoginUrl
def schema112 : List Field := [
  { name := "url", presence := .required, ty := .str },
  { name := "forward_text", presence := .optional, ty := .str },
  { name := "bot_username", presence := .optional, ty := .str },
  { name := "request_write_access", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema112 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema112]
  · rfl

-- object SwitchInlineQueryChosenChat
def schema113 : List Field := [
  { name := "query", presence := .optional, ty := .str },
  { name := "allow_user_chats", presence := .optional, ty := .bool },
  { name := "allow_bot_chats", presence := .optional, ty := .bool },
  { name := "allow_group_chats", presence := .optional, ty := .bool },
  { name := "allow_channel_chats", presence := .optional, ty := .bool }
]

-- object CopyTextButton
def schema114 : List Field := [
  { name := "text", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema114 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema114]
  · rfl

-- object CallbackQuery
def schema115 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "message", presence := .optional, ty := (.reference "MaybeInaccessibleMessage") },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "chat_instance", presence := .required, ty := .str },
  { name := "data", presence := .optional, ty := .str },
  { name := "game_short_name", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema115 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema115]
  · rfl
example (actual : List String) (h : RequiredPresent schema115 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema115]
  · rfl
example (actual : List String) (h : RequiredPresent schema115 actual) : "chat_instance" ∈ actual := by
  apply h { name := "chat_instance", presence := .required, ty := .str }
  · simp [schema115]
  · rfl

-- object WidgetQueryTypeData
def schema116 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "wallet_card", presence := .optional, ty := (.reference "TonWalletCard") }
]
example (actual : List String) (h : RequiredPresent schema116 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema116]
  · rfl

-- object WidgetQueryTypeSignData
def schema117 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "wallet", presence := .required, ty := (.reference "WidgetQueryWallet") },
  { name := "sign_data", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema117 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema117]
  · rfl
example (actual : List String) (h : RequiredPresent schema117 actual) : "wallet" ∈ actual := by
  apply h { name := "wallet", presence := .required, ty := (.reference "WidgetQueryWallet") }
  · simp [schema117]
  · rfl
example (actual : List String) (h : RequiredPresent schema117 actual) : "sign_data" ∈ actual := by
  apply h { name := "sign_data", presence := .required, ty := .str }
  · simp [schema117]
  · rfl

-- object WidgetQueryTypeSentTransaction
def schema118 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "wallet", presence := .required, ty := (.reference "WidgetQueryWallet") },
  { name := "msg_hash", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema118 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema118]
  · rfl
example (actual : List String) (h : RequiredPresent schema118 actual) : "wallet" ∈ actual := by
  apply h { name := "wallet", presence := .required, ty := (.reference "WidgetQueryWallet") }
  · simp [schema118]
  · rfl
example (actual : List String) (h : RequiredPresent schema118 actual) : "msg_hash" ∈ actual := by
  apply h { name := "msg_hash", presence := .required, ty := .str }
  · simp [schema118]
  · rfl

-- object WidgetQueryWallet
def schema119 : List Field := [
  { name := "address", presence := .required, ty := .str },
  { name := "amount", presence := .required, ty := .str },
  { name := "public_key", presence := .optional, ty := .str },
  { name := "state_init", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema119 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema119]
  · rfl
example (actual : List String) (h : RequiredPresent schema119 actual) : "amount" ∈ actual := by
  apply h { name := "amount", presence := .required, ty := .str }
  · simp [schema119]
  · rfl

-- object WidgetQuery
def schema120 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "chat", presence := .optional, ty := (.reference "Chat") },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "chat_instance", presence := .required, ty := .str },
  { name := "chat_type", presence := .optional, ty := .str },
  { name := "type", presence := .required, ty := (.reference "WidgetQueryType") },
  { name := "data", presence := .required, ty := .str },
  { name := "widget_id", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema120 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema120]
  · rfl
example (actual : List String) (h : RequiredPresent schema120 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema120]
  · rfl
example (actual : List String) (h : RequiredPresent schema120 actual) : "chat_instance" ∈ actual := by
  apply h { name := "chat_instance", presence := .required, ty := .str }
  · simp [schema120]
  · rfl
example (actual : List String) (h : RequiredPresent schema120 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := (.reference "WidgetQueryType") }
  · simp [schema120]
  · rfl
example (actual : List String) (h : RequiredPresent schema120 actual) : "data" ∈ actual := by
  apply h { name := "data", presence := .required, ty := .str }
  · simp [schema120]
  · rfl

-- object SharedWidgetQuery
def schema121 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "type", presence := .required, ty := (.reference "WidgetQueryType") },
  { name := "data", presence := .required, ty := .str },
  { name := "widget_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema121 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema121]
  · rfl
example (actual : List String) (h : RequiredPresent schema121 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema121]
  · rfl
example (actual : List String) (h : RequiredPresent schema121 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := (.reference "WidgetQueryType") }
  · simp [schema121]
  · rfl
example (actual : List String) (h : RequiredPresent schema121 actual) : "data" ∈ actual := by
  apply h { name := "data", presence := .required, ty := .str }
  · simp [schema121]
  · rfl
example (actual : List String) (h : RequiredPresent schema121 actual) : "widget_id" ∈ actual := by
  apply h { name := "widget_id", presence := .required, ty := .str }
  · simp [schema121]
  · rfl

-- object ForceReply
def schema122 : List Field := [
  { name := "force_reply", presence := .required, ty := .trueOnly },
  { name := "input_field_placeholder", presence := .optional, ty := .str },
  { name := "selective", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema122 actual) : "force_reply" ∈ actual := by
  apply h { name := "force_reply", presence := .required, ty := .trueOnly }
  · simp [schema122]
  · rfl

-- object Community
def schema123 : List Field := [
  { name := "id", presence := .required, ty := .integer },
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema123 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema123]
  · rfl
example (actual : List String) (h : RequiredPresent schema123 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema123]
  · rfl

-- object ChatPhoto
def schema124 : List Field := [
  { name := "small_file_id", presence := .required, ty := .str },
  { name := "small_file_unique_id", presence := .required, ty := .str },
  { name := "big_file_id", presence := .required, ty := .str },
  { name := "big_file_unique_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema124 actual) : "small_file_id" ∈ actual := by
  apply h { name := "small_file_id", presence := .required, ty := .str }
  · simp [schema124]
  · rfl
example (actual : List String) (h : RequiredPresent schema124 actual) : "small_file_unique_id" ∈ actual := by
  apply h { name := "small_file_unique_id", presence := .required, ty := .str }
  · simp [schema124]
  · rfl
example (actual : List String) (h : RequiredPresent schema124 actual) : "big_file_id" ∈ actual := by
  apply h { name := "big_file_id", presence := .required, ty := .str }
  · simp [schema124]
  · rfl
example (actual : List String) (h : RequiredPresent schema124 actual) : "big_file_unique_id" ∈ actual := by
  apply h { name := "big_file_unique_id", presence := .required, ty := .str }
  · simp [schema124]
  · rfl

-- object ChatInviteLink
def schema125 : List Field := [
  { name := "invite_link", presence := .required, ty := .str },
  { name := "creator", presence := .required, ty := (.reference "User") },
  { name := "creates_join_request", presence := .required, ty := .bool },
  { name := "is_primary", presence := .required, ty := .bool },
  { name := "is_revoked", presence := .required, ty := .bool },
  { name := "name", presence := .optional, ty := .str },
  { name := "expire_date", presence := .optional, ty := .integer },
  { name := "member_limit", presence := .optional, ty := .integer },
  { name := "pending_join_request_count", presence := .optional, ty := .integer },
  { name := "subscription_period", presence := .optional, ty := .integer },
  { name := "subscription_price", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema125 actual) : "invite_link" ∈ actual := by
  apply h { name := "invite_link", presence := .required, ty := .str }
  · simp [schema125]
  · rfl
example (actual : List String) (h : RequiredPresent schema125 actual) : "creator" ∈ actual := by
  apply h { name := "creator", presence := .required, ty := (.reference "User") }
  · simp [schema125]
  · rfl
example (actual : List String) (h : RequiredPresent schema125 actual) : "creates_join_request" ∈ actual := by
  apply h { name := "creates_join_request", presence := .required, ty := .bool }
  · simp [schema125]
  · rfl
example (actual : List String) (h : RequiredPresent schema125 actual) : "is_primary" ∈ actual := by
  apply h { name := "is_primary", presence := .required, ty := .bool }
  · simp [schema125]
  · rfl
example (actual : List String) (h : RequiredPresent schema125 actual) : "is_revoked" ∈ actual := by
  apply h { name := "is_revoked", presence := .required, ty := .bool }
  · simp [schema125]
  · rfl

-- object ChatAdministratorRights
def schema126 : List Field := [
  { name := "is_anonymous", presence := .required, ty := .bool },
  { name := "can_manage_chat", presence := .required, ty := .bool },
  { name := "can_delete_messages", presence := .required, ty := .bool },
  { name := "can_manage_video_chats", presence := .required, ty := .bool },
  { name := "can_restrict_members", presence := .required, ty := .bool },
  { name := "can_promote_members", presence := .required, ty := .bool },
  { name := "can_change_info", presence := .required, ty := .bool },
  { name := "can_invite_users", presence := .required, ty := .bool },
  { name := "can_post_stories", presence := .required, ty := .bool },
  { name := "can_edit_stories", presence := .required, ty := .bool },
  { name := "can_delete_stories", presence := .required, ty := .bool },
  { name := "can_post_messages", presence := .optional, ty := .bool },
  { name := "can_edit_messages", presence := .optional, ty := .bool },
  { name := "can_pin_messages", presence := .optional, ty := .bool },
  { name := "can_manage_topics", presence := .optional, ty := .bool },
  { name := "can_manage_direct_messages", presence := .optional, ty := .bool },
  { name := "can_manage_tags", presence := .optional, ty := .bool },
  { name := "can_send_welcome_messages", presence := .required, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema126 actual) : "is_anonymous" ∈ actual := by
  apply h { name := "is_anonymous", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_manage_chat" ∈ actual := by
  apply h { name := "can_manage_chat", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_delete_messages" ∈ actual := by
  apply h { name := "can_delete_messages", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_manage_video_chats" ∈ actual := by
  apply h { name := "can_manage_video_chats", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_restrict_members" ∈ actual := by
  apply h { name := "can_restrict_members", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_promote_members" ∈ actual := by
  apply h { name := "can_promote_members", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_change_info" ∈ actual := by
  apply h { name := "can_change_info", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_invite_users" ∈ actual := by
  apply h { name := "can_invite_users", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_post_stories" ∈ actual := by
  apply h { name := "can_post_stories", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_edit_stories" ∈ actual := by
  apply h { name := "can_edit_stories", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_delete_stories" ∈ actual := by
  apply h { name := "can_delete_stories", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl
example (actual : List String) (h : RequiredPresent schema126 actual) : "can_send_welcome_messages" ∈ actual := by
  apply h { name := "can_send_welcome_messages", presence := .required, ty := .bool }
  · simp [schema126]
  · rfl

-- object ChatMemberUpdated
def schema127 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "date", presence := .required, ty := .integer },
  { name := "old_chat_member", presence := .required, ty := (.reference "ChatMember") },
  { name := "new_chat_member", presence := .required, ty := (.reference "ChatMember") },
  { name := "invite_link", presence := .optional, ty := (.reference "ChatInviteLink") },
  { name := "via_join_request", presence := .optional, ty := .bool },
  { name := "via_chat_folder_invite_link", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema127 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema127]
  · rfl
example (actual : List String) (h : RequiredPresent schema127 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema127]
  · rfl
example (actual : List String) (h : RequiredPresent schema127 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema127]
  · rfl
example (actual : List String) (h : RequiredPresent schema127 actual) : "old_chat_member" ∈ actual := by
  apply h { name := "old_chat_member", presence := .required, ty := (.reference "ChatMember") }
  · simp [schema127]
  · rfl
example (actual : List String) (h : RequiredPresent schema127 actual) : "new_chat_member" ∈ actual := by
  apply h { name := "new_chat_member", presence := .required, ty := (.reference "ChatMember") }
  · simp [schema127]
  · rfl

-- object ChatMemberOwner
def schema128 : List Field := [
  { name := "status", presence := .required, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "is_anonymous", presence := .required, ty := .bool },
  { name := "custom_title", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema128 actual) : "status" ∈ actual := by
  apply h { name := "status", presence := .required, ty := .str }
  · simp [schema128]
  · rfl
example (actual : List String) (h : RequiredPresent schema128 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema128]
  · rfl
example (actual : List String) (h : RequiredPresent schema128 actual) : "is_anonymous" ∈ actual := by
  apply h { name := "is_anonymous", presence := .required, ty := .bool }
  · simp [schema128]
  · rfl

-- object ChatMemberAdministrator
def schema129 : List Field := [
  { name := "status", presence := .required, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "can_be_edited", presence := .required, ty := .bool },
  { name := "is_anonymous", presence := .required, ty := .bool },
  { name := "can_manage_chat", presence := .required, ty := .bool },
  { name := "can_delete_messages", presence := .required, ty := .bool },
  { name := "can_manage_video_chats", presence := .required, ty := .bool },
  { name := "can_restrict_members", presence := .required, ty := .bool },
  { name := "can_promote_members", presence := .required, ty := .bool },
  { name := "can_change_info", presence := .required, ty := .bool },
  { name := "can_invite_users", presence := .required, ty := .bool },
  { name := "can_post_stories", presence := .required, ty := .bool },
  { name := "can_edit_stories", presence := .required, ty := .bool },
  { name := "can_delete_stories", presence := .required, ty := .bool },
  { name := "can_post_messages", presence := .optional, ty := .bool },
  { name := "can_edit_messages", presence := .optional, ty := .bool },
  { name := "can_pin_messages", presence := .optional, ty := .bool },
  { name := "can_manage_topics", presence := .optional, ty := .bool },
  { name := "can_manage_direct_messages", presence := .optional, ty := .bool },
  { name := "can_manage_tags", presence := .optional, ty := .bool },
  { name := "can_send_welcome_messages", presence := .required, ty := .bool },
  { name := "custom_title", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema129 actual) : "status" ∈ actual := by
  apply h { name := "status", presence := .required, ty := .str }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_be_edited" ∈ actual := by
  apply h { name := "can_be_edited", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "is_anonymous" ∈ actual := by
  apply h { name := "is_anonymous", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_manage_chat" ∈ actual := by
  apply h { name := "can_manage_chat", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_delete_messages" ∈ actual := by
  apply h { name := "can_delete_messages", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_manage_video_chats" ∈ actual := by
  apply h { name := "can_manage_video_chats", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_restrict_members" ∈ actual := by
  apply h { name := "can_restrict_members", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_promote_members" ∈ actual := by
  apply h { name := "can_promote_members", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_change_info" ∈ actual := by
  apply h { name := "can_change_info", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_invite_users" ∈ actual := by
  apply h { name := "can_invite_users", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_post_stories" ∈ actual := by
  apply h { name := "can_post_stories", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_edit_stories" ∈ actual := by
  apply h { name := "can_edit_stories", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_delete_stories" ∈ actual := by
  apply h { name := "can_delete_stories", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl
example (actual : List String) (h : RequiredPresent schema129 actual) : "can_send_welcome_messages" ∈ actual := by
  apply h { name := "can_send_welcome_messages", presence := .required, ty := .bool }
  · simp [schema129]
  · rfl

-- object ChatMemberMember
def schema130 : List Field := [
  { name := "status", presence := .required, ty := .str },
  { name := "tag", presence := .optional, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "until_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema130 actual) : "status" ∈ actual := by
  apply h { name := "status", presence := .required, ty := .str }
  · simp [schema130]
  · rfl
example (actual : List String) (h : RequiredPresent schema130 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema130]
  · rfl

-- object ChatMemberRestricted
def schema131 : List Field := [
  { name := "status", presence := .required, ty := .str },
  { name := "tag", presence := .optional, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "is_member", presence := .required, ty := .bool },
  { name := "can_send_messages", presence := .required, ty := .bool },
  { name := "can_send_audios", presence := .required, ty := .bool },
  { name := "can_send_documents", presence := .required, ty := .bool },
  { name := "can_send_photos", presence := .required, ty := .bool },
  { name := "can_send_videos", presence := .required, ty := .bool },
  { name := "can_send_video_notes", presence := .required, ty := .bool },
  { name := "can_send_voice_notes", presence := .required, ty := .bool },
  { name := "can_send_polls", presence := .required, ty := .bool },
  { name := "can_send_other_messages", presence := .required, ty := .bool },
  { name := "can_add_web_page_previews", presence := .required, ty := .bool },
  { name := "can_react_to_messages", presence := .required, ty := .bool },
  { name := "can_edit_tag", presence := .required, ty := .bool },
  { name := "can_change_info", presence := .required, ty := .bool },
  { name := "can_invite_users", presence := .required, ty := .bool },
  { name := "can_pin_messages", presence := .required, ty := .bool },
  { name := "can_manage_topics", presence := .required, ty := .bool },
  { name := "until_date", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema131 actual) : "status" ∈ actual := by
  apply h { name := "status", presence := .required, ty := .str }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "is_member" ∈ actual := by
  apply h { name := "is_member", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_messages" ∈ actual := by
  apply h { name := "can_send_messages", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_audios" ∈ actual := by
  apply h { name := "can_send_audios", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_documents" ∈ actual := by
  apply h { name := "can_send_documents", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_photos" ∈ actual := by
  apply h { name := "can_send_photos", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_videos" ∈ actual := by
  apply h { name := "can_send_videos", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_video_notes" ∈ actual := by
  apply h { name := "can_send_video_notes", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_voice_notes" ∈ actual := by
  apply h { name := "can_send_voice_notes", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_polls" ∈ actual := by
  apply h { name := "can_send_polls", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_send_other_messages" ∈ actual := by
  apply h { name := "can_send_other_messages", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_add_web_page_previews" ∈ actual := by
  apply h { name := "can_add_web_page_previews", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_react_to_messages" ∈ actual := by
  apply h { name := "can_react_to_messages", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_edit_tag" ∈ actual := by
  apply h { name := "can_edit_tag", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_change_info" ∈ actual := by
  apply h { name := "can_change_info", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_invite_users" ∈ actual := by
  apply h { name := "can_invite_users", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_pin_messages" ∈ actual := by
  apply h { name := "can_pin_messages", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "can_manage_topics" ∈ actual := by
  apply h { name := "can_manage_topics", presence := .required, ty := .bool }
  · simp [schema131]
  · rfl
example (actual : List String) (h : RequiredPresent schema131 actual) : "until_date" ∈ actual := by
  apply h { name := "until_date", presence := .required, ty := .integer }
  · simp [schema131]
  · rfl

-- object ChatMemberLeft
def schema132 : List Field := [
  { name := "status", presence := .required, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema132 actual) : "status" ∈ actual := by
  apply h { name := "status", presence := .required, ty := .str }
  · simp [schema132]
  · rfl
example (actual : List String) (h : RequiredPresent schema132 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema132]
  · rfl

-- object ChatMemberBanned
def schema133 : List Field := [
  { name := "status", presence := .required, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "until_date", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema133 actual) : "status" ∈ actual := by
  apply h { name := "status", presence := .required, ty := .str }
  · simp [schema133]
  · rfl
example (actual : List String) (h : RequiredPresent schema133 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema133]
  · rfl
example (actual : List String) (h : RequiredPresent schema133 actual) : "until_date" ∈ actual := by
  apply h { name := "until_date", presence := .required, ty := .integer }
  · simp [schema133]
  · rfl

-- object ChatJoinRequest
def schema134 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "user_chat_id", presence := .required, ty := .integer },
  { name := "date", presence := .required, ty := .integer },
  { name := "bio", presence := .optional, ty := .str },
  { name := "invite_link", presence := .optional, ty := (.reference "ChatInviteLink") },
  { name := "query_id", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema134 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema134]
  · rfl
example (actual : List String) (h : RequiredPresent schema134 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema134]
  · rfl
example (actual : List String) (h : RequiredPresent schema134 actual) : "user_chat_id" ∈ actual := by
  apply h { name := "user_chat_id", presence := .required, ty := .integer }
  · simp [schema134]
  · rfl
example (actual : List String) (h : RequiredPresent schema134 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema134]
  · rfl

-- object ChatPermissions
def schema135 : List Field := [
  { name := "can_send_messages", presence := .optional, ty := .bool },
  { name := "can_send_audios", presence := .optional, ty := .bool },
  { name := "can_send_documents", presence := .optional, ty := .bool },
  { name := "can_send_photos", presence := .optional, ty := .bool },
  { name := "can_send_videos", presence := .optional, ty := .bool },
  { name := "can_send_video_notes", presence := .optional, ty := .bool },
  { name := "can_send_voice_notes", presence := .optional, ty := .bool },
  { name := "can_send_polls", presence := .optional, ty := .bool },
  { name := "can_send_other_messages", presence := .optional, ty := .bool },
  { name := "can_add_web_page_previews", presence := .optional, ty := .bool },
  { name := "can_react_to_messages", presence := .optional, ty := .bool },
  { name := "can_edit_tag", presence := .optional, ty := .bool },
  { name := "can_change_info", presence := .optional, ty := .bool },
  { name := "can_invite_users", presence := .optional, ty := .bool },
  { name := "can_pin_messages", presence := .optional, ty := .bool },
  { name := "can_manage_topics", presence := .optional, ty := .bool }
]

-- object Birthdate
def schema136 : List Field := [
  { name := "day", presence := .required, ty := .integer },
  { name := "month", presence := .required, ty := .integer },
  { name := "year", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema136 actual) : "day" ∈ actual := by
  apply h { name := "day", presence := .required, ty := .integer }
  · simp [schema136]
  · rfl
example (actual : List String) (h : RequiredPresent schema136 actual) : "month" ∈ actual := by
  apply h { name := "month", presence := .required, ty := .integer }
  · simp [schema136]
  · rfl

-- object BusinessIntro
def schema137 : List Field := [
  { name := "title", presence := .optional, ty := .str },
  { name := "message", presence := .optional, ty := .str },
  { name := "sticker", presence := .optional, ty := (.reference "Sticker") }
]

-- object BusinessLocation
def schema138 : List Field := [
  { name := "address", presence := .required, ty := .str },
  { name := "location", presence := .optional, ty := (.reference "Location") }
]
example (actual : List String) (h : RequiredPresent schema138 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema138]
  · rfl

-- object BusinessOpeningHoursInterval
def schema139 : List Field := [
  { name := "opening_minute", presence := .required, ty := .integer },
  { name := "closing_minute", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema139 actual) : "opening_minute" ∈ actual := by
  apply h { name := "opening_minute", presence := .required, ty := .integer }
  · simp [schema139]
  · rfl
example (actual : List String) (h : RequiredPresent schema139 actual) : "closing_minute" ∈ actual := by
  apply h { name := "closing_minute", presence := .required, ty := .integer }
  · simp [schema139]
  · rfl

-- object BusinessOpeningHours
def schema140 : List Field := [
  { name := "time_zone_name", presence := .required, ty := .str },
  { name := "opening_hours", presence := .required, ty := (.array (.reference "BusinessOpeningHoursInterval")) }
]
example (actual : List String) (h : RequiredPresent schema140 actual) : "time_zone_name" ∈ actual := by
  apply h { name := "time_zone_name", presence := .required, ty := .str }
  · simp [schema140]
  · rfl
example (actual : List String) (h : RequiredPresent schema140 actual) : "opening_hours" ∈ actual := by
  apply h { name := "opening_hours", presence := .required, ty := (.array (.reference "BusinessOpeningHoursInterval")) }
  · simp [schema140]
  · rfl

-- object UserRating
def schema141 : List Field := [
  { name := "level", presence := .required, ty := .integer },
  { name := "rating", presence := .required, ty := .integer },
  { name := "current_level_rating", presence := .required, ty := .integer },
  { name := "next_level_rating", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema141 actual) : "level" ∈ actual := by
  apply h { name := "level", presence := .required, ty := .integer }
  · simp [schema141]
  · rfl
example (actual : List String) (h : RequiredPresent schema141 actual) : "rating" ∈ actual := by
  apply h { name := "rating", presence := .required, ty := .integer }
  · simp [schema141]
  · rfl
example (actual : List String) (h : RequiredPresent schema141 actual) : "current_level_rating" ∈ actual := by
  apply h { name := "current_level_rating", presence := .required, ty := .integer }
  · simp [schema141]
  · rfl

-- object AreaPosition
def schema142 : List Field := [
  { name := "x_percentage", presence := .required, ty := .number },
  { name := "y_percentage", presence := .required, ty := .number },
  { name := "width_percentage", presence := .required, ty := .number },
  { name := "height_percentage", presence := .required, ty := .number },
  { name := "rotation_angle", presence := .required, ty := .number },
  { name := "corner_radius_percentage", presence := .required, ty := .number }
]
example (actual : List String) (h : RequiredPresent schema142 actual) : "x_percentage" ∈ actual := by
  apply h { name := "x_percentage", presence := .required, ty := .number }
  · simp [schema142]
  · rfl
example (actual : List String) (h : RequiredPresent schema142 actual) : "y_percentage" ∈ actual := by
  apply h { name := "y_percentage", presence := .required, ty := .number }
  · simp [schema142]
  · rfl
example (actual : List String) (h : RequiredPresent schema142 actual) : "width_percentage" ∈ actual := by
  apply h { name := "width_percentage", presence := .required, ty := .number }
  · simp [schema142]
  · rfl
example (actual : List String) (h : RequiredPresent schema142 actual) : "height_percentage" ∈ actual := by
  apply h { name := "height_percentage", presence := .required, ty := .number }
  · simp [schema142]
  · rfl
example (actual : List String) (h : RequiredPresent schema142 actual) : "rotation_angle" ∈ actual := by
  apply h { name := "rotation_angle", presence := .required, ty := .number }
  · simp [schema142]
  · rfl
example (actual : List String) (h : RequiredPresent schema142 actual) : "corner_radius_percentage" ∈ actual := by
  apply h { name := "corner_radius_percentage", presence := .required, ty := .number }
  · simp [schema142]
  · rfl

-- object TonNft
def schema143 : List Field := [
  { name := "address", presence := .required, ty := .str },
  { name := "collection_address", presence := .optional, ty := .str },
  { name := "index", presence := .required, ty := .str },
  { name := "name", presence := .required, ty := .str },
  { name := "description", presence := .required, ty := .str },
  { name := "attributes", presence := .optional, ty := (.array (.reference "TonNftAttribute")) },
  { name := "gift", presence := .optional, ty := (.reference "UniqueGift") }
]
example (actual : List String) (h : RequiredPresent schema143 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema143]
  · rfl
example (actual : List String) (h : RequiredPresent schema143 actual) : "index" ∈ actual := by
  apply h { name := "index", presence := .required, ty := .str }
  · simp [schema143]
  · rfl
example (actual : List String) (h : RequiredPresent schema143 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema143]
  · rfl
example (actual : List String) (h : RequiredPresent schema143 actual) : "description" ∈ actual := by
  apply h { name := "description", presence := .required, ty := .str }
  · simp [schema143]
  · rfl

-- object TonNftAttribute
def schema144 : List Field := [
  { name := "trait_type", presence := .required, ty := .str },
  { name := "value", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema144 actual) : "trait_type" ∈ actual := by
  apply h { name := "trait_type", presence := .required, ty := .str }
  · simp [schema144]
  · rfl
example (actual : List String) (h : RequiredPresent schema144 actual) : "value" ∈ actual := by
  apply h { name := "value", presence := .required, ty := .str }
  · simp [schema144]
  · rfl

-- object TonWalletCardSticker
def schema145 : List Field := [
  { name := "position", presence := .required, ty := (.reference "AreaPosition") },
  { name := "nft", presence := .required, ty := (.reference "TonNft") }
]
example (actual : List String) (h : RequiredPresent schema145 actual) : "position" ∈ actual := by
  apply h { name := "position", presence := .required, ty := (.reference "AreaPosition") }
  · simp [schema145]
  · rfl
example (actual : List String) (h : RequiredPresent schema145 actual) : "nft" ∈ actual := by
  apply h { name := "nft", presence := .required, ty := (.reference "TonNft") }
  · simp [schema145]
  · rfl

-- object TonWalletCard
def schema146 : List Field := [
  { name := "address", presence := .required, ty := .str },
  { name := "amount", presence := .required, ty := .str },
  { name := "stickers", presence := .required, ty := (.array (.reference "TonWalletCardSticker")) },
  { name := "background_nft_address", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema146 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema146]
  · rfl
example (actual : List String) (h : RequiredPresent schema146 actual) : "amount" ∈ actual := by
  apply h { name := "amount", presence := .required, ty := .str }
  · simp [schema146]
  · rfl
example (actual : List String) (h : RequiredPresent schema146 actual) : "stickers" ∈ actual := by
  apply h { name := "stickers", presence := .required, ty := (.array (.reference "TonWalletCardSticker")) }
  · simp [schema146]
  · rfl

-- object EmojiTypeEmoji
def schema147 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "emoji", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema147 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema147]
  · rfl
example (actual : List String) (h : RequiredPresent schema147 actual) : "emoji" ∈ actual := by
  apply h { name := "emoji", presence := .required, ty := .str }
  · simp [schema147]
  · rfl

-- object EmojiTypeCustomEmoji
def schema148 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "custom_emoji_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema148 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema148]
  · rfl
example (actual : List String) (h : RequiredPresent schema148 actual) : "custom_emoji_id" ∈ actual := by
  apply h { name := "custom_emoji_id", presence := .required, ty := .str }
  · simp [schema148]
  · rfl

-- object ChatShareThemeEmoji
def schema149 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "emojis", presence := .required, ty := (.array (.reference "EmojiType")) },
  { name := "background_backdrop_id", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema149 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema149]
  · rfl
example (actual : List String) (h : RequiredPresent schema149 actual) : "emojis" ∈ actual := by
  apply h { name := "emojis", presence := .required, ty := (.array (.reference "EmojiType")) }
  · simp [schema149]
  · rfl

-- object ChatShareThemeUniqueGift
def schema150 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "gift", presence := .required, ty := (.reference "UniqueGift") }
]
example (actual : List String) (h : RequiredPresent schema150 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema150]
  · rfl
example (actual : List String) (h : RequiredPresent schema150 actual) : "gift" ∈ actual := by
  apply h { name := "gift", presence := .required, ty := (.reference "UniqueGift") }
  · simp [schema150]
  · rfl

-- object ChatShareThemeBackdrops
def schema151 : List Field := [
  { name := "backdrops", presence := .required, ty := (.array (.reference "ChatShareThemeBackdrop")) }
]
example (actual : List String) (h : RequiredPresent schema151 actual) : "backdrops" ∈ actual := by
  apply h { name := "backdrops", presence := .required, ty := (.array (.reference "ChatShareThemeBackdrop")) }
  · simp [schema151]
  · rfl

-- object ChatShareThemeBackdrop
def schema152 : List Field := [
  { name := "id", presence := .required, ty := .integer },
  { name := "name", presence := .required, ty := .str },
  { name := "colors", presence := .required, ty := (.reference "UniqueGiftBackdropColors") }
]
example (actual : List String) (h : RequiredPresent schema152 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .integer }
  · simp [schema152]
  · rfl
example (actual : List String) (h : RequiredPresent schema152 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema152]
  · rfl
example (actual : List String) (h : RequiredPresent schema152 actual) : "colors" ∈ actual := by
  apply h { name := "colors", presence := .required, ty := (.reference "UniqueGiftBackdropColors") }
  · simp [schema152]
  · rfl

-- object LocationAddress
def schema153 : List Field := [
  { name := "country_code", presence := .required, ty := .str },
  { name := "state", presence := .optional, ty := .str },
  { name := "city", presence := .optional, ty := .str },
  { name := "street", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema153 actual) : "country_code" ∈ actual := by
  apply h { name := "country_code", presence := .required, ty := .str }
  · simp [schema153]
  · rfl

-- object StoryAreaTypeLocation
def schema154 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "address", presence := .optional, ty := (.reference "LocationAddress") }
]
example (actual : List String) (h : RequiredPresent schema154 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema154]
  · rfl
example (actual : List String) (h : RequiredPresent schema154 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema154]
  · rfl
example (actual : List String) (h : RequiredPresent schema154 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema154]
  · rfl

-- object StoryAreaTypeSuggestedReaction
def schema155 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "reaction_type", presence := .required, ty := (.reference "ReactionType") },
  { name := "is_dark", presence := .optional, ty := .bool },
  { name := "is_flipped", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema155 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema155]
  · rfl
example (actual : List String) (h : RequiredPresent schema155 actual) : "reaction_type" ∈ actual := by
  apply h { name := "reaction_type", presence := .required, ty := (.reference "ReactionType") }
  · simp [schema155]
  · rfl

-- object StoryAreaTypeLink
def schema156 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "url", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema156 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema156]
  · rfl
example (actual : List String) (h : RequiredPresent schema156 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema156]
  · rfl

-- object StoryAreaTypeWeather
def schema157 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "temperature", presence := .required, ty := .number },
  { name := "emoji", presence := .required, ty := .str },
  { name := "background_color", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema157 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema157]
  · rfl
example (actual : List String) (h : RequiredPresent schema157 actual) : "temperature" ∈ actual := by
  apply h { name := "temperature", presence := .required, ty := .number }
  · simp [schema157]
  · rfl
example (actual : List String) (h : RequiredPresent schema157 actual) : "emoji" ∈ actual := by
  apply h { name := "emoji", presence := .required, ty := .str }
  · simp [schema157]
  · rfl
example (actual : List String) (h : RequiredPresent schema157 actual) : "background_color" ∈ actual := by
  apply h { name := "background_color", presence := .required, ty := .integer }
  · simp [schema157]
  · rfl

-- object StoryAreaTypeUniqueGift
def schema158 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema158 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema158]
  · rfl
example (actual : List String) (h : RequiredPresent schema158 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema158]
  · rfl

-- object StoryArea
def schema159 : List Field := [
  { name := "position", presence := .required, ty := (.reference "AreaPosition") },
  { name := "type", presence := .required, ty := (.reference "StoryAreaType") }
]
example (actual : List String) (h : RequiredPresent schema159 actual) : "position" ∈ actual := by
  apply h { name := "position", presence := .required, ty := (.reference "AreaPosition") }
  · simp [schema159]
  · rfl
example (actual : List String) (h : RequiredPresent schema159 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := (.reference "StoryAreaType") }
  · simp [schema159]
  · rfl

-- object ChatLocation
def schema160 : List Field := [
  { name := "location", presence := .required, ty := (.reference "Location") },
  { name := "address", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema160 actual) : "location" ∈ actual := by
  apply h { name := "location", presence := .required, ty := (.reference "Location") }
  · simp [schema160]
  · rfl
example (actual : List String) (h : RequiredPresent schema160 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema160]
  · rfl

-- object ReactionTypeEmoji
def schema161 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "emoji", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema161 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema161]
  · rfl
example (actual : List String) (h : RequiredPresent schema161 actual) : "emoji" ∈ actual := by
  apply h { name := "emoji", presence := .required, ty := .str }
  · simp [schema161]
  · rfl

-- object ReactionTypeCustomEmoji
def schema162 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "custom_emoji_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema162 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema162]
  · rfl
example (actual : List String) (h : RequiredPresent schema162 actual) : "custom_emoji_id" ∈ actual := by
  apply h { name := "custom_emoji_id", presence := .required, ty := .str }
  · simp [schema162]
  · rfl

-- object ReactionTypePaid
def schema163 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema163 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema163]
  · rfl

-- object ReactionCount
def schema164 : List Field := [
  { name := "type", presence := .required, ty := (.reference "ReactionType") },
  { name := "total_count", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema164 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := (.reference "ReactionType") }
  · simp [schema164]
  · rfl
example (actual : List String) (h : RequiredPresent schema164 actual) : "total_count" ∈ actual := by
  apply h { name := "total_count", presence := .required, ty := .integer }
  · simp [schema164]
  · rfl

-- object MessageReactionUpdated
def schema165 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "user", presence := .optional, ty := (.reference "User") },
  { name := "actor_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "date", presence := .required, ty := .integer },
  { name := "old_reaction", presence := .required, ty := (.array (.reference "ReactionType")) },
  { name := "new_reaction", presence := .required, ty := (.array (.reference "ReactionType")) }
]
example (actual : List String) (h : RequiredPresent schema165 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema165]
  · rfl
example (actual : List String) (h : RequiredPresent schema165 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema165]
  · rfl
example (actual : List String) (h : RequiredPresent schema165 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema165]
  · rfl
example (actual : List String) (h : RequiredPresent schema165 actual) : "old_reaction" ∈ actual := by
  apply h { name := "old_reaction", presence := .required, ty := (.array (.reference "ReactionType")) }
  · simp [schema165]
  · rfl
example (actual : List String) (h : RequiredPresent schema165 actual) : "new_reaction" ∈ actual := by
  apply h { name := "new_reaction", presence := .required, ty := (.array (.reference "ReactionType")) }
  · simp [schema165]
  · rfl

-- object MessageReactionCountUpdated
def schema166 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "date", presence := .required, ty := .integer },
  { name := "reactions", presence := .required, ty := (.array (.reference "ReactionCount")) }
]
example (actual : List String) (h : RequiredPresent schema166 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema166]
  · rfl
example (actual : List String) (h : RequiredPresent schema166 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema166]
  · rfl
example (actual : List String) (h : RequiredPresent schema166 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema166]
  · rfl
example (actual : List String) (h : RequiredPresent schema166 actual) : "reactions" ∈ actual := by
  apply h { name := "reactions", presence := .required, ty := (.array (.reference "ReactionCount")) }
  · simp [schema166]
  · rfl

-- object ForumTopic
def schema167 : List Field := [
  { name := "message_thread_id", presence := .required, ty := .integer },
  { name := "name", presence := .required, ty := .str },
  { name := "icon_color", presence := .required, ty := .integer },
  { name := "icon_custom_emoji_id", presence := .optional, ty := .str },
  { name := "is_name_implicit", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema167 actual) : "message_thread_id" ∈ actual := by
  apply h { name := "message_thread_id", presence := .required, ty := .integer }
  · simp [schema167]
  · rfl
example (actual : List String) (h : RequiredPresent schema167 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema167]
  · rfl
example (actual : List String) (h : RequiredPresent schema167 actual) : "icon_color" ∈ actual := by
  apply h { name := "icon_color", presence := .required, ty := .integer }
  · simp [schema167]
  · rfl

-- object GiftBackground
def schema168 : List Field := [
  { name := "center_color", presence := .required, ty := .integer },
  { name := "edge_color", presence := .required, ty := .integer },
  { name := "text_color", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema168 actual) : "center_color" ∈ actual := by
  apply h { name := "center_color", presence := .required, ty := .integer }
  · simp [schema168]
  · rfl
example (actual : List String) (h : RequiredPresent schema168 actual) : "edge_color" ∈ actual := by
  apply h { name := "edge_color", presence := .required, ty := .integer }
  · simp [schema168]
  · rfl
example (actual : List String) (h : RequiredPresent schema168 actual) : "text_color" ∈ actual := by
  apply h { name := "text_color", presence := .required, ty := .integer }
  · simp [schema168]
  · rfl

-- object Gift
def schema169 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "sticker", presence := .required, ty := (.reference "Sticker") },
  { name := "star_count", presence := .required, ty := .integer },
  { name := "upgrade_star_count", presence := .optional, ty := .integer },
  { name := "is_premium", presence := .optional, ty := .trueOnly },
  { name := "has_colors", presence := .optional, ty := .trueOnly },
  { name := "total_count", presence := .optional, ty := .integer },
  { name := "remaining_count", presence := .optional, ty := .integer },
  { name := "personal_total_count", presence := .optional, ty := .integer },
  { name := "personal_remaining_count", presence := .optional, ty := .integer },
  { name := "background", presence := .optional, ty := (.reference "GiftBackground") },
  { name := "unique_gift_variant_count", presence := .optional, ty := .integer },
  { name := "publisher_chat", presence := .optional, ty := (.reference "Chat") }
]
example (actual : List String) (h : RequiredPresent schema169 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema169]
  · rfl
example (actual : List String) (h : RequiredPresent schema169 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := (.reference "Sticker") }
  · simp [schema169]
  · rfl
example (actual : List String) (h : RequiredPresent schema169 actual) : "star_count" ∈ actual := by
  apply h { name := "star_count", presence := .required, ty := .integer }
  · simp [schema169]
  · rfl

-- object Gifts
def schema170 : List Field := [
  { name := "gifts", presence := .required, ty := (.array (.reference "Gift")) }
]
example (actual : List String) (h : RequiredPresent schema170 actual) : "gifts" ∈ actual := by
  apply h { name := "gifts", presence := .required, ty := (.array (.reference "Gift")) }
  · simp [schema170]
  · rfl

-- object UniqueGiftModel
def schema171 : List Field := [
  { name := "name", presence := .required, ty := .str },
  { name := "sticker", presence := .required, ty := (.reference "Sticker") },
  { name := "rarity_per_mille", presence := .required, ty := .integer },
  { name := "rarity", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema171 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema171]
  · rfl
example (actual : List String) (h : RequiredPresent schema171 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := (.reference "Sticker") }
  · simp [schema171]
  · rfl
example (actual : List String) (h : RequiredPresent schema171 actual) : "rarity_per_mille" ∈ actual := by
  apply h { name := "rarity_per_mille", presence := .required, ty := .integer }
  · simp [schema171]
  · rfl

-- object UniqueGiftSymbol
def schema172 : List Field := [
  { name := "name", presence := .required, ty := .str },
  { name := "sticker", presence := .required, ty := (.reference "Sticker") },
  { name := "rarity_per_mille", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema172 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema172]
  · rfl
example (actual : List String) (h : RequiredPresent schema172 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := (.reference "Sticker") }
  · simp [schema172]
  · rfl
example (actual : List String) (h : RequiredPresent schema172 actual) : "rarity_per_mille" ∈ actual := by
  apply h { name := "rarity_per_mille", presence := .required, ty := .integer }
  · simp [schema172]
  · rfl

-- object UniqueGiftBackdropColors
def schema173 : List Field := [
  { name := "center_color", presence := .required, ty := .integer },
  { name := "edge_color", presence := .required, ty := .integer },
  { name := "symbol_color", presence := .required, ty := .integer },
  { name := "text_color", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema173 actual) : "center_color" ∈ actual := by
  apply h { name := "center_color", presence := .required, ty := .integer }
  · simp [schema173]
  · rfl
example (actual : List String) (h : RequiredPresent schema173 actual) : "edge_color" ∈ actual := by
  apply h { name := "edge_color", presence := .required, ty := .integer }
  · simp [schema173]
  · rfl
example (actual : List String) (h : RequiredPresent schema173 actual) : "symbol_color" ∈ actual := by
  apply h { name := "symbol_color", presence := .required, ty := .integer }
  · simp [schema173]
  · rfl
example (actual : List String) (h : RequiredPresent schema173 actual) : "text_color" ∈ actual := by
  apply h { name := "text_color", presence := .required, ty := .integer }
  · simp [schema173]
  · rfl

-- object UniqueGiftBackdrop
def schema174 : List Field := [
  { name := "name", presence := .required, ty := .str },
  { name := "colors", presence := .required, ty := (.reference "UniqueGiftBackdropColors") },
  { name := "rarity_per_mille", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema174 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema174]
  · rfl
example (actual : List String) (h : RequiredPresent schema174 actual) : "colors" ∈ actual := by
  apply h { name := "colors", presence := .required, ty := (.reference "UniqueGiftBackdropColors") }
  · simp [schema174]
  · rfl
example (actual : List String) (h : RequiredPresent schema174 actual) : "rarity_per_mille" ∈ actual := by
  apply h { name := "rarity_per_mille", presence := .required, ty := .integer }
  · simp [schema174]
  · rfl

-- object UniqueGiftColors
def schema175 : List Field := [
  { name := "model_custom_emoji_id", presence := .required, ty := .str },
  { name := "symbol_custom_emoji_id", presence := .required, ty := .str },
  { name := "light_theme_main_color", presence := .required, ty := .integer },
  { name := "light_theme_other_colors", presence := .required, ty := (.array .integer) },
  { name := "dark_theme_main_color", presence := .required, ty := .integer },
  { name := "dark_theme_other_colors", presence := .required, ty := (.array .integer) }
]
example (actual : List String) (h : RequiredPresent schema175 actual) : "model_custom_emoji_id" ∈ actual := by
  apply h { name := "model_custom_emoji_id", presence := .required, ty := .str }
  · simp [schema175]
  · rfl
example (actual : List String) (h : RequiredPresent schema175 actual) : "symbol_custom_emoji_id" ∈ actual := by
  apply h { name := "symbol_custom_emoji_id", presence := .required, ty := .str }
  · simp [schema175]
  · rfl
example (actual : List String) (h : RequiredPresent schema175 actual) : "light_theme_main_color" ∈ actual := by
  apply h { name := "light_theme_main_color", presence := .required, ty := .integer }
  · simp [schema175]
  · rfl
example (actual : List String) (h : RequiredPresent schema175 actual) : "light_theme_other_colors" ∈ actual := by
  apply h { name := "light_theme_other_colors", presence := .required, ty := (.array .integer) }
  · simp [schema175]
  · rfl
example (actual : List String) (h : RequiredPresent schema175 actual) : "dark_theme_main_color" ∈ actual := by
  apply h { name := "dark_theme_main_color", presence := .required, ty := .integer }
  · simp [schema175]
  · rfl
example (actual : List String) (h : RequiredPresent schema175 actual) : "dark_theme_other_colors" ∈ actual := by
  apply h { name := "dark_theme_other_colors", presence := .required, ty := (.array .integer) }
  · simp [schema175]
  · rfl

-- object UniqueGift
def schema176 : List Field := [
  { name := "gift_id", presence := .required, ty := .str },
  { name := "base_name", presence := .required, ty := .str },
  { name := "name", presence := .required, ty := .str },
  { name := "number", presence := .required, ty := .integer },
  { name := "model", presence := .required, ty := (.reference "UniqueGiftModel") },
  { name := "symbol", presence := .required, ty := (.reference "UniqueGiftSymbol") },
  { name := "backdrop", presence := .required, ty := (.reference "UniqueGiftBackdrop") },
  { name := "is_premium", presence := .optional, ty := .trueOnly },
  { name := "is_burned", presence := .optional, ty := .trueOnly },
  { name := "is_from_blockchain", presence := .optional, ty := .trueOnly },
  { name := "colors", presence := .optional, ty := (.reference "UniqueGiftColors") },
  { name := "publisher_chat", presence := .optional, ty := (.reference "Chat") }
]
example (actual : List String) (h : RequiredPresent schema176 actual) : "gift_id" ∈ actual := by
  apply h { name := "gift_id", presence := .required, ty := .str }
  · simp [schema176]
  · rfl
example (actual : List String) (h : RequiredPresent schema176 actual) : "base_name" ∈ actual := by
  apply h { name := "base_name", presence := .required, ty := .str }
  · simp [schema176]
  · rfl
example (actual : List String) (h : RequiredPresent schema176 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema176]
  · rfl
example (actual : List String) (h : RequiredPresent schema176 actual) : "number" ∈ actual := by
  apply h { name := "number", presence := .required, ty := .integer }
  · simp [schema176]
  · rfl
example (actual : List String) (h : RequiredPresent schema176 actual) : "model" ∈ actual := by
  apply h { name := "model", presence := .required, ty := (.reference "UniqueGiftModel") }
  · simp [schema176]
  · rfl
example (actual : List String) (h : RequiredPresent schema176 actual) : "symbol" ∈ actual := by
  apply h { name := "symbol", presence := .required, ty := (.reference "UniqueGiftSymbol") }
  · simp [schema176]
  · rfl
example (actual : List String) (h : RequiredPresent schema176 actual) : "backdrop" ∈ actual := by
  apply h { name := "backdrop", presence := .required, ty := (.reference "UniqueGiftBackdrop") }
  · simp [schema176]
  · rfl

-- object GiftInfo
def schema177 : List Field := [
  { name := "gift", presence := .required, ty := (.reference "Gift") },
  { name := "owned_gift_id", presence := .optional, ty := .str },
  { name := "convert_star_count", presence := .optional, ty := .integer },
  { name := "prepaid_upgrade_star_count", presence := .optional, ty := .integer },
  { name := "is_upgrade_separate", presence := .optional, ty := .trueOnly },
  { name := "can_be_upgraded", presence := .optional, ty := .trueOnly },
  { name := "text", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "is_private", presence := .optional, ty := .trueOnly },
  { name := "unique_gift_number", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema177 actual) : "gift" ∈ actual := by
  apply h { name := "gift", presence := .required, ty := (.reference "Gift") }
  · simp [schema177]
  · rfl

-- object UniqueGiftInfo
def schema178 : List Field := [
  { name := "gift", presence := .required, ty := (.reference "UniqueGift") },
  { name := "origin", presence := .required, ty := .str },
  { name := "text", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "is_private", presence := .optional, ty := .trueOnly },
  { name := "last_resale_currency", presence := .optional, ty := .str },
  { name := "last_resale_amount", presence := .optional, ty := .integer },
  { name := "owned_gift_id", presence := .optional, ty := .str },
  { name := "transfer_star_count", presence := .optional, ty := .integer },
  { name := "next_transfer_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema178 actual) : "gift" ∈ actual := by
  apply h { name := "gift", presence := .required, ty := (.reference "UniqueGift") }
  · simp [schema178]
  · rfl
example (actual : List String) (h : RequiredPresent schema178 actual) : "origin" ∈ actual := by
  apply h { name := "origin", presence := .required, ty := .str }
  · simp [schema178]
  · rfl

-- object OwnedGiftRegular
def schema179 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "gift", presence := .required, ty := (.reference "Gift") },
  { name := "owned_gift_id", presence := .optional, ty := .str },
  { name := "sender_user", presence := .optional, ty := (.reference "User") },
  { name := "send_date", presence := .required, ty := .integer },
  { name := "text", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "is_private", presence := .optional, ty := .trueOnly },
  { name := "is_saved", presence := .optional, ty := .trueOnly },
  { name := "can_be_upgraded", presence := .optional, ty := .trueOnly },
  { name := "was_refunded", presence := .optional, ty := .trueOnly },
  { name := "convert_star_count", presence := .optional, ty := .integer },
  { name := "prepaid_upgrade_star_count", presence := .optional, ty := .integer },
  { name := "is_upgrade_separate", presence := .optional, ty := .trueOnly },
  { name := "unique_gift_number", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema179 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema179]
  · rfl
example (actual : List String) (h : RequiredPresent schema179 actual) : "gift" ∈ actual := by
  apply h { name := "gift", presence := .required, ty := (.reference "Gift") }
  · simp [schema179]
  · rfl
example (actual : List String) (h : RequiredPresent schema179 actual) : "send_date" ∈ actual := by
  apply h { name := "send_date", presence := .required, ty := .integer }
  · simp [schema179]
  · rfl

-- object OwnedGiftUnique
def schema180 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "gift", presence := .required, ty := (.reference "UniqueGift") },
  { name := "owned_gift_id", presence := .optional, ty := .str },
  { name := "sender_user", presence := .optional, ty := (.reference "User") },
  { name := "send_date", presence := .required, ty := .integer },
  { name := "is_saved", presence := .optional, ty := .trueOnly },
  { name := "can_be_transferred", presence := .optional, ty := .trueOnly },
  { name := "transfer_star_count", presence := .optional, ty := .integer },
  { name := "next_transfer_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema180 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema180]
  · rfl
example (actual : List String) (h : RequiredPresent schema180 actual) : "gift" ∈ actual := by
  apply h { name := "gift", presence := .required, ty := (.reference "UniqueGift") }
  · simp [schema180]
  · rfl
example (actual : List String) (h : RequiredPresent schema180 actual) : "send_date" ∈ actual := by
  apply h { name := "send_date", presence := .required, ty := .integer }
  · simp [schema180]
  · rfl

-- object OwnedGifts
def schema181 : List Field := [
  { name := "total_count", presence := .required, ty := .integer },
  { name := "gifts", presence := .required, ty := (.array (.reference "OwnedGift")) },
  { name := "next_offset", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema181 actual) : "total_count" ∈ actual := by
  apply h { name := "total_count", presence := .required, ty := .integer }
  · simp [schema181]
  · rfl
example (actual : List String) (h : RequiredPresent schema181 actual) : "gifts" ∈ actual := by
  apply h { name := "gifts", presence := .required, ty := (.array (.reference "OwnedGift")) }
  · simp [schema181]
  · rfl

-- object BotAccessSettings
def schema182 : List Field := [
  { name := "is_access_restricted", presence := .required, ty := .bool },
  { name := "added_users", presence := .optional, ty := (.array (.reference "User")) }
]
example (actual : List String) (h : RequiredPresent schema182 actual) : "is_access_restricted" ∈ actual := by
  apply h { name := "is_access_restricted", presence := .required, ty := .bool }
  · simp [schema182]
  · rfl

-- object AcceptedGiftTypes
def schema183 : List Field := [
  { name := "unlimited_gifts", presence := .required, ty := .bool },
  { name := "limited_gifts", presence := .required, ty := .bool },
  { name := "unique_gifts", presence := .required, ty := .bool },
  { name := "premium_subscription", presence := .required, ty := .bool },
  { name := "gifts_from_channels", presence := .required, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema183 actual) : "unlimited_gifts" ∈ actual := by
  apply h { name := "unlimited_gifts", presence := .required, ty := .bool }
  · simp [schema183]
  · rfl
example (actual : List String) (h : RequiredPresent schema183 actual) : "limited_gifts" ∈ actual := by
  apply h { name := "limited_gifts", presence := .required, ty := .bool }
  · simp [schema183]
  · rfl
example (actual : List String) (h : RequiredPresent schema183 actual) : "unique_gifts" ∈ actual := by
  apply h { name := "unique_gifts", presence := .required, ty := .bool }
  · simp [schema183]
  · rfl
example (actual : List String) (h : RequiredPresent schema183 actual) : "premium_subscription" ∈ actual := by
  apply h { name := "premium_subscription", presence := .required, ty := .bool }
  · simp [schema183]
  · rfl
example (actual : List String) (h : RequiredPresent schema183 actual) : "gifts_from_channels" ∈ actual := by
  apply h { name := "gifts_from_channels", presence := .required, ty := .bool }
  · simp [schema183]
  · rfl

-- object StarAmount
def schema184 : List Field := [
  { name := "amount", presence := .required, ty := .integer },
  { name := "nanostar_amount", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema184 actual) : "amount" ∈ actual := by
  apply h { name := "amount", presence := .required, ty := .integer }
  · simp [schema184]
  · rfl

-- object BotCommand
def schema185 : List Field := [
  { name := "command", presence := .required, ty := .str },
  { name := "description", presence := .required, ty := .str },
  { name := "is_ephemeral", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema185 actual) : "command" ∈ actual := by
  apply h { name := "command", presence := .required, ty := .str }
  · simp [schema185]
  · rfl
example (actual : List String) (h : RequiredPresent schema185 actual) : "description" ∈ actual := by
  apply h { name := "description", presence := .required, ty := .str }
  · simp [schema185]
  · rfl

-- object BotCommandScopeDefault
def schema186 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema186 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema186]
  · rfl

-- object BotCommandScopeAllPrivateChats
def schema187 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema187 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema187]
  · rfl

-- object BotCommandScopeAllGroupChats
def schema188 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema188 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema188]
  · rfl

-- object BotCommandScopeAllChatAdministrators
def schema189 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema189 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema189]
  · rfl

-- object BotCommandScopeChat
def schema190 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema190 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema190]
  · rfl
example (actual : List String) (h : RequiredPresent schema190 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema190]
  · rfl

-- object BotCommandScopeChatAdministrators
def schema191 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema191 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema191]
  · rfl
example (actual : List String) (h : RequiredPresent schema191 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema191]
  · rfl

-- object BotCommandScopeChatMember
def schema192 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema192 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema192]
  · rfl
example (actual : List String) (h : RequiredPresent schema192 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema192]
  · rfl
example (actual : List String) (h : RequiredPresent schema192 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema192]
  · rfl

-- object BotName
def schema193 : List Field := [
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema193 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema193]
  · rfl

-- object BotDescription
def schema194 : List Field := [
  { name := "description", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema194 actual) : "description" ∈ actual := by
  apply h { name := "description", presence := .required, ty := .str }
  · simp [schema194]
  · rfl

-- object BotShortDescription
def schema195 : List Field := [
  { name := "short_description", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema195 actual) : "short_description" ∈ actual := by
  apply h { name := "short_description", presence := .required, ty := .str }
  · simp [schema195]
  · rfl

-- object MenuButtonCommands
def schema196 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema196 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema196]
  · rfl

-- object MenuButtonWebApp
def schema197 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := .str },
  { name := "web_app", presence := .required, ty := (.reference "WebAppInfo") }
]
example (actual : List String) (h : RequiredPresent schema197 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema197]
  · rfl
example (actual : List String) (h : RequiredPresent schema197 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema197]
  · rfl
example (actual : List String) (h : RequiredPresent schema197 actual) : "web_app" ∈ actual := by
  apply h { name := "web_app", presence := .required, ty := (.reference "WebAppInfo") }
  · simp [schema197]
  · rfl

-- object MenuButtonDefault
def schema198 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema198 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema198]
  · rfl

-- object ChatBoostSourcePremium
def schema199 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema199 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema199]
  · rfl
example (actual : List String) (h : RequiredPresent schema199 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema199]
  · rfl

-- object ChatBoostSourceGiftCode
def schema200 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema200 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema200]
  · rfl
example (actual : List String) (h : RequiredPresent schema200 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema200]
  · rfl

-- object ChatBoostSourceGiveaway
def schema201 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "giveaway_message_id", presence := .required, ty := .integer },
  { name := "user", presence := .optional, ty := (.reference "User") },
  { name := "prize_star_count", presence := .optional, ty := .integer },
  { name := "is_unclaimed", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema201 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema201]
  · rfl
example (actual : List String) (h : RequiredPresent schema201 actual) : "giveaway_message_id" ∈ actual := by
  apply h { name := "giveaway_message_id", presence := .required, ty := .integer }
  · simp [schema201]
  · rfl

-- object ChatBoost
def schema202 : List Field := [
  { name := "boost_id", presence := .required, ty := .str },
  { name := "add_date", presence := .required, ty := .integer },
  { name := "expiration_date", presence := .required, ty := .integer },
  { name := "source", presence := .required, ty := (.reference "ChatBoostSource") }
]
example (actual : List String) (h : RequiredPresent schema202 actual) : "boost_id" ∈ actual := by
  apply h { name := "boost_id", presence := .required, ty := .str }
  · simp [schema202]
  · rfl
example (actual : List String) (h : RequiredPresent schema202 actual) : "add_date" ∈ actual := by
  apply h { name := "add_date", presence := .required, ty := .integer }
  · simp [schema202]
  · rfl
example (actual : List String) (h : RequiredPresent schema202 actual) : "expiration_date" ∈ actual := by
  apply h { name := "expiration_date", presence := .required, ty := .integer }
  · simp [schema202]
  · rfl
example (actual : List String) (h : RequiredPresent schema202 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := (.reference "ChatBoostSource") }
  · simp [schema202]
  · rfl

-- object ChatBoostUpdated
def schema203 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "boost", presence := .required, ty := (.reference "ChatBoost") }
]
example (actual : List String) (h : RequiredPresent schema203 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema203]
  · rfl
example (actual : List String) (h : RequiredPresent schema203 actual) : "boost" ∈ actual := by
  apply h { name := "boost", presence := .required, ty := (.reference "ChatBoost") }
  · simp [schema203]
  · rfl

-- object ChatBoostRemoved
def schema204 : List Field := [
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "boost_id", presence := .required, ty := .str },
  { name := "remove_date", presence := .required, ty := .integer },
  { name := "source", presence := .required, ty := (.reference "ChatBoostSource") }
]
example (actual : List String) (h : RequiredPresent schema204 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema204]
  · rfl
example (actual : List String) (h : RequiredPresent schema204 actual) : "boost_id" ∈ actual := by
  apply h { name := "boost_id", presence := .required, ty := .str }
  · simp [schema204]
  · rfl
example (actual : List String) (h : RequiredPresent schema204 actual) : "remove_date" ∈ actual := by
  apply h { name := "remove_date", presence := .required, ty := .integer }
  · simp [schema204]
  · rfl
example (actual : List String) (h : RequiredPresent schema204 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := (.reference "ChatBoostSource") }
  · simp [schema204]
  · rfl

-- object ChatOwnerLeft
def schema205 : List Field := [
  { name := "new_owner", presence := .optional, ty := (.reference "User") }
]

-- object ChatOwnerChanged
def schema206 : List Field := [
  { name := "new_owner", presence := .required, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema206 actual) : "new_owner" ∈ actual := by
  apply h { name := "new_owner", presence := .required, ty := (.reference "User") }
  · simp [schema206]
  · rfl

-- object UserChatBoosts
def schema207 : List Field := [
  { name := "boosts", presence := .required, ty := (.array (.reference "ChatBoost")) }
]
example (actual : List String) (h : RequiredPresent schema207 actual) : "boosts" ∈ actual := by
  apply h { name := "boosts", presence := .required, ty := (.array (.reference "ChatBoost")) }
  · simp [schema207]
  · rfl

-- object BusinessBotRights
def schema208 : List Field := [
  { name := "can_reply", presence := .optional, ty := .trueOnly },
  { name := "can_read_messages", presence := .optional, ty := .trueOnly },
  { name := "can_delete_sent_messages", presence := .optional, ty := .trueOnly },
  { name := "can_delete_all_messages", presence := .optional, ty := .trueOnly },
  { name := "can_edit_name", presence := .optional, ty := .trueOnly },
  { name := "can_edit_bio", presence := .optional, ty := .trueOnly },
  { name := "can_edit_profile_photo", presence := .optional, ty := .trueOnly },
  { name := "can_edit_username", presence := .optional, ty := .trueOnly },
  { name := "can_change_gift_settings", presence := .optional, ty := .trueOnly },
  { name := "can_view_gifts_and_stars", presence := .optional, ty := .trueOnly },
  { name := "can_convert_gifts_to_stars", presence := .optional, ty := .trueOnly },
  { name := "can_transfer_and_upgrade_gifts", presence := .optional, ty := .trueOnly },
  { name := "can_transfer_stars", presence := .optional, ty := .trueOnly },
  { name := "can_manage_stories", presence := .optional, ty := .trueOnly }
]

-- object BusinessConnection
def schema209 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "user_chat_id", presence := .required, ty := .integer },
  { name := "date", presence := .required, ty := .integer },
  { name := "rights", presence := .optional, ty := (.reference "BusinessBotRights") },
  { name := "is_enabled", presence := .required, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema209 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema209]
  · rfl
example (actual : List String) (h : RequiredPresent schema209 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema209]
  · rfl
example (actual : List String) (h : RequiredPresent schema209 actual) : "user_chat_id" ∈ actual := by
  apply h { name := "user_chat_id", presence := .required, ty := .integer }
  · simp [schema209]
  · rfl
example (actual : List String) (h : RequiredPresent schema209 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema209]
  · rfl
example (actual : List String) (h : RequiredPresent schema209 actual) : "is_enabled" ∈ actual := by
  apply h { name := "is_enabled", presence := .required, ty := .bool }
  · simp [schema209]
  · rfl

-- object BusinessMessagesDeleted
def schema210 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "message_ids", presence := .required, ty := (.array .integer) }
]
example (actual : List String) (h : RequiredPresent schema210 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema210]
  · rfl
example (actual : List String) (h : RequiredPresent schema210 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema210]
  · rfl
example (actual : List String) (h : RequiredPresent schema210 actual) : "message_ids" ∈ actual := by
  apply h { name := "message_ids", presence := .required, ty := (.array .integer) }
  · simp [schema210]
  · rfl

-- object SentWebAppMessage
def schema211 : List Field := [
  { name := "inline_message_id", presence := .optional, ty := .str }
]

-- object SentGuestMessage
def schema212 : List Field := [
  { name := "inline_message_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema212 actual) : "inline_message_id" ∈ actual := by
  apply h { name := "inline_message_id", presence := .required, ty := .str }
  · simp [schema212]
  · rfl

-- object PreparedInlineMessage
def schema213 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "expiration_date", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema213 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema213]
  · rfl
example (actual : List String) (h : RequiredPresent schema213 actual) : "expiration_date" ∈ actual := by
  apply h { name := "expiration_date", presence := .required, ty := .integer }
  · simp [schema213]
  · rfl

-- object PreparedKeyboardButton
def schema214 : List Field := [
  { name := "id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema214 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema214]
  · rfl

-- object ResponseParameters
def schema215 : List Field := [
  { name := "migrate_to_chat_id", presence := .optional, ty := .integer },
  { name := "retry_after", presence := .optional, ty := .integer }
]

-- object InputMediaAnimation
def schema216 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "thumbnail", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "has_spoiler", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema216 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema216]
  · rfl
example (actual : List String) (h : RequiredPresent schema216 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema216]
  · rfl

-- object InputMediaAudio
def schema217 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "thumbnail", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "performer", presence := .optional, ty := .str },
  { name := "title", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema217 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema217]
  · rfl
example (actual : List String) (h : RequiredPresent schema217 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema217]
  · rfl

-- object InputMediaDocument
def schema218 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "thumbnail", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "disable_content_type_detection", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema218 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema218]
  · rfl
example (actual : List String) (h : RequiredPresent schema218 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema218]
  · rfl

-- object InputMediaLink
def schema219 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "url", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema219 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema219]
  · rfl
example (actual : List String) (h : RequiredPresent schema219 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema219]
  · rfl

-- object InputMediaLivePhoto
def schema220 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "has_spoiler", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema220 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema220]
  · rfl
example (actual : List String) (h : RequiredPresent schema220 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema220]
  · rfl
example (actual : List String) (h : RequiredPresent schema220 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := .str }
  · simp [schema220]
  · rfl

-- object InputMediaLocation
def schema221 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "horizontal_accuracy", presence := .optional, ty := .number }
]
example (actual : List String) (h : RequiredPresent schema221 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema221]
  · rfl
example (actual : List String) (h : RequiredPresent schema221 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema221]
  · rfl
example (actual : List String) (h : RequiredPresent schema221 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema221]
  · rfl

-- object InputMediaPhoto
def schema222 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "has_spoiler", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema222 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema222]
  · rfl
example (actual : List String) (h : RequiredPresent schema222 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema222]
  · rfl

-- object InputMediaSticker
def schema223 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "emoji", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema223 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema223]
  · rfl
example (actual : List String) (h : RequiredPresent schema223 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema223]
  · rfl

-- object InputMediaVenue
def schema224 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "title", presence := .required, ty := .str },
  { name := "address", presence := .required, ty := .str },
  { name := "foursquare_id", presence := .optional, ty := .str },
  { name := "foursquare_type", presence := .optional, ty := .str },
  { name := "google_place_id", presence := .optional, ty := .str },
  { name := "google_place_type", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema224 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema224]
  · rfl
example (actual : List String) (h : RequiredPresent schema224 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema224]
  · rfl
example (actual : List String) (h : RequiredPresent schema224 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema224]
  · rfl
example (actual : List String) (h : RequiredPresent schema224 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema224]
  · rfl
example (actual : List String) (h : RequiredPresent schema224 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema224]
  · rfl

-- object InputMediaVideo
def schema225 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "thumbnail", presence := .optional, ty := .str },
  { name := "cover", presence := .optional, ty := .str },
  { name := "start_timestamp", presence := .optional, ty := .integer },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "supports_streaming", presence := .optional, ty := .bool },
  { name := "has_spoiler", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema225 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema225]
  · rfl
example (actual : List String) (h : RequiredPresent schema225 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema225]
  · rfl

-- object InputMediaVoiceNote
def schema226 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "duration", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema226 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema226]
  · rfl
example (actual : List String) (h : RequiredPresent schema226 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema226]
  · rfl

-- object InputPaidMediaLivePhoto
def schema227 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema227 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema227]
  · rfl
example (actual : List String) (h : RequiredPresent schema227 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema227]
  · rfl
example (actual : List String) (h : RequiredPresent schema227 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := .str }
  · simp [schema227]
  · rfl

-- object InputPaidMediaPhoto
def schema228 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema228 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema228]
  · rfl
example (actual : List String) (h : RequiredPresent schema228 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema228]
  · rfl

-- object InputPaidMediaVideo
def schema229 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := .str },
  { name := "thumbnail", presence := .optional, ty := .str },
  { name := "cover", presence := .optional, ty := .str },
  { name := "start_timestamp", presence := .optional, ty := .integer },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "supports_streaming", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema229 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema229]
  · rfl
example (actual : List String) (h : RequiredPresent schema229 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .str }
  · simp [schema229]
  · rfl

-- object InputProfilePhotoStatic
def schema230 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema230 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema230]
  · rfl
example (actual : List String) (h : RequiredPresent schema230 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := .str }
  · simp [schema230]
  · rfl

-- object InputProfilePhotoAnimated
def schema231 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "animation", presence := .required, ty := .str },
  { name := "main_frame_timestamp", presence := .optional, ty := .number }
]
example (actual : List String) (h : RequiredPresent schema231 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema231]
  · rfl
example (actual : List String) (h : RequiredPresent schema231 actual) : "animation" ∈ actual := by
  apply h { name := "animation", presence := .required, ty := .str }
  · simp [schema231]
  · rfl

-- object InputStoryContentPhoto
def schema232 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema232 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema232]
  · rfl
example (actual : List String) (h : RequiredPresent schema232 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := .str }
  · simp [schema232]
  · rfl

-- object InputStoryContentVideo
def schema233 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "video", presence := .required, ty := .str },
  { name := "duration", presence := .optional, ty := .number },
  { name := "cover_frame_timestamp", presence := .optional, ty := .number },
  { name := "is_animation", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema233 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema233]
  · rfl
example (actual : List String) (h : RequiredPresent schema233 actual) : "video" ∈ actual := by
  apply h { name := "video", presence := .required, ty := .str }
  · simp [schema233]
  · rfl

-- method sendMessage
def schema234 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "text", presence := .required, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "link_preview_options", presence := .optional, ty := (.reference "LinkPreviewOptions") },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema234 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema234]
  · rfl

-- method forwardMessage
def schema235 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "from_chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "video_start_timestamp", presence := .optional, ty := .integer },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "message_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema235 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema235]
  · rfl
example (actual : List String) (h : RequiredPresent schema235 actual) : "from_chat_id" ∈ actual := by
  apply h { name := "from_chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema235]
  · rfl
example (actual : List String) (h : RequiredPresent schema235 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema235]
  · rfl

-- method forwardMessages
def schema236 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "from_chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_ids", presence := .required, ty := (.array .integer) },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema236 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema236]
  · rfl
example (actual : List String) (h : RequiredPresent schema236 actual) : "from_chat_id" ∈ actual := by
  apply h { name := "from_chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema236]
  · rfl
example (actual : List String) (h : RequiredPresent schema236 actual) : "message_ids" ∈ actual := by
  apply h { name := "message_ids", presence := .required, ty := (.array .integer) }
  · simp [schema236]
  · rfl

-- method copyMessage
def schema237 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "from_chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "video_start_timestamp", presence := .optional, ty := .integer },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema237 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema237]
  · rfl
example (actual : List String) (h : RequiredPresent schema237 actual) : "from_chat_id" ∈ actual := by
  apply h { name := "from_chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema237]
  · rfl
example (actual : List String) (h : RequiredPresent schema237 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema237]
  · rfl

-- method copyMessages
def schema238 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "from_chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_ids", presence := .required, ty := (.array .integer) },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "remove_caption", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema238 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema238]
  · rfl
example (actual : List String) (h : RequiredPresent schema238 actual) : "from_chat_id" ∈ actual := by
  apply h { name := "from_chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema238]
  · rfl
example (actual : List String) (h : RequiredPresent schema238 actual) : "message_ids" ∈ actual := by
  apply h { name := "message_ids", presence := .required, ty := (.array .integer) }
  · simp [schema238]
  · rfl

-- method sendPhoto
def schema239 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "photo", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "has_spoiler", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema239 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema239]
  · rfl

-- method sendLivePhoto
def schema240 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "live_photo", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "photo", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "has_spoiler", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema240 actual) : "live_photo" ∈ actual := by
  apply h { name := "live_photo", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema240]
  · rfl
example (actual : List String) (h : RequiredPresent schema240 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema240]
  · rfl

-- method sendAudio
def schema241 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "audio", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "performer", presence := .optional, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "thumbnail", presence := .optional, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema241 actual) : "audio" ∈ actual := by
  apply h { name := "audio", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema241]
  · rfl

-- method sendDocument
def schema242 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "document", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "thumbnail", presence := .optional, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "disable_content_type_detection", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema242 actual) : "document" ∈ actual := by
  apply h { name := "document", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema242]
  · rfl

-- method sendVideo
def schema243 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "video", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "thumbnail", presence := .optional, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "cover", presence := .optional, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "start_timestamp", presence := .optional, ty := .integer },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "has_spoiler", presence := .optional, ty := .bool },
  { name := "supports_streaming", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema243 actual) : "video" ∈ actual := by
  apply h { name := "video", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema243]
  · rfl

-- method sendAnimation
def schema244 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "animation", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "thumbnail", presence := .optional, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "has_spoiler", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema244 actual) : "animation" ∈ actual := by
  apply h { name := "animation", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema244]
  · rfl

-- method sendVoice
def schema245 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "voice", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema245 actual) : "voice" ∈ actual := by
  apply h { name := "voice", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema245]
  · rfl

-- method sendVideoNote
def schema246 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "video_note", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "duration", presence := .optional, ty := .integer },
  { name := "length", presence := .optional, ty := .integer },
  { name := "thumbnail", presence := .optional, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema246 actual) : "video_note" ∈ actual := by
  apply h { name := "video_note", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema246]
  · rfl

-- method sendWidget
def schema247 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "html", presence := .required, ty := .str },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "public_data", presence := .optional, ty := .str },
  { name := "chat_data", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "allow_queries", presence := .optional, ty := .bool },
  { name := "is_shared", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema247 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema247]
  · rfl
example (actual : List String) (h : RequiredPresent schema247 actual) : "html" ∈ actual := by
  apply h { name := "html", presence := .required, ty := .str }
  · simp [schema247]
  · rfl

-- method sendSharedWidget
def schema248 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "widget_id", presence := .required, ty := .str },
  { name := "chat_data", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema248 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema248]
  · rfl
example (actual : List String) (h : RequiredPresent schema248 actual) : "widget_id" ∈ actual := by
  apply h { name := "widget_id", presence := .required, ty := .str }
  · simp [schema248]
  · rfl

-- method sendPaidMedia
def schema249 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "star_count", presence := .required, ty := .integer },
  { name := "media", presence := .required, ty := (.array (.reference "InputPaidMedia")) },
  { name := "payload", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema249 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema249]
  · rfl
example (actual : List String) (h : RequiredPresent schema249 actual) : "star_count" ∈ actual := by
  apply h { name := "star_count", presence := .required, ty := .integer }
  · simp [schema249]
  · rfl
example (actual : List String) (h : RequiredPresent schema249 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := (.array (.reference "InputPaidMedia")) }
  · simp [schema249]
  · rfl

-- method sendMediaGroup
def schema250 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "media", presence := .required, ty := .unknown },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") }
]
example (actual : List String) (h : RequiredPresent schema250 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema250]
  · rfl
example (actual : List String) (h : RequiredPresent schema250 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := .unknown }
  · simp [schema250]
  · rfl

-- method sendLocation
def schema251 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "horizontal_accuracy", presence := .optional, ty := .number },
  { name := "live_period", presence := .optional, ty := .integer },
  { name := "heading", presence := .optional, ty := .integer },
  { name := "proximity_alert_radius", presence := .optional, ty := .integer },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema251 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema251]
  · rfl
example (actual : List String) (h : RequiredPresent schema251 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema251]
  · rfl

-- method sendVenue
def schema252 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "title", presence := .required, ty := .str },
  { name := "address", presence := .required, ty := .str },
  { name := "foursquare_id", presence := .optional, ty := .str },
  { name := "foursquare_type", presence := .optional, ty := .str },
  { name := "google_place_id", presence := .optional, ty := .str },
  { name := "google_place_type", presence := .optional, ty := .str },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema252 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema252]
  · rfl
example (actual : List String) (h : RequiredPresent schema252 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema252]
  · rfl
example (actual : List String) (h : RequiredPresent schema252 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema252]
  · rfl
example (actual : List String) (h : RequiredPresent schema252 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema252]
  · rfl

-- method sendContact
def schema253 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "phone_number", presence := .required, ty := .str },
  { name := "first_name", presence := .required, ty := .str },
  { name := "last_name", presence := .optional, ty := .str },
  { name := "vcard", presence := .optional, ty := .str },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema253 actual) : "phone_number" ∈ actual := by
  apply h { name := "phone_number", presence := .required, ty := .str }
  · simp [schema253]
  · rfl
example (actual : List String) (h : RequiredPresent schema253 actual) : "first_name" ∈ actual := by
  apply h { name := "first_name", presence := .required, ty := .str }
  · simp [schema253]
  · rfl

-- method sendPoll
def schema254 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "question", presence := .required, ty := .str },
  { name := "question_parse_mode", presence := .optional, ty := .str },
  { name := "question_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "options", presence := .required, ty := (.array (.reference "InputPollOption")) },
  { name := "is_anonymous", presence := .optional, ty := .bool },
  { name := "type", presence := .optional, ty := .str },
  { name := "allows_multiple_answers", presence := .optional, ty := .bool },
  { name := "allows_revoting", presence := .optional, ty := .bool },
  { name := "shuffle_options", presence := .optional, ty := .bool },
  { name := "allow_adding_options", presence := .optional, ty := .bool },
  { name := "hide_results_until_closes", presence := .optional, ty := .bool },
  { name := "members_only", presence := .optional, ty := .bool },
  { name := "country_codes", presence := .optional, ty := (.array .str) },
  { name := "correct_option_ids", presence := .optional, ty := (.array .integer) },
  { name := "explanation", presence := .optional, ty := .str },
  { name := "explanation_parse_mode", presence := .optional, ty := .str },
  { name := "explanation_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "explanation_media", presence := .optional, ty := (.reference "InputPollMedia") },
  { name := "open_period", presence := .optional, ty := .integer },
  { name := "close_date", presence := .optional, ty := .integer },
  { name := "is_closed", presence := .optional, ty := .bool },
  { name := "description", presence := .optional, ty := .str },
  { name := "description_parse_mode", presence := .optional, ty := .str },
  { name := "description_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "media", presence := .optional, ty := (.reference "InputPollMedia") },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema254 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema254]
  · rfl
example (actual : List String) (h : RequiredPresent schema254 actual) : "question" ∈ actual := by
  apply h { name := "question", presence := .required, ty := .str }
  · simp [schema254]
  · rfl
example (actual : List String) (h : RequiredPresent schema254 actual) : "options" ∈ actual := by
  apply h { name := "options", presence := .required, ty := (.array (.reference "InputPollOption")) }
  · simp [schema254]
  · rfl

-- method sendChecklist
def schema255 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "checklist", presence := .required, ty := (.reference "InputChecklist") },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema255 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema255]
  · rfl
example (actual : List String) (h : RequiredPresent schema255 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema255]
  · rfl
example (actual : List String) (h : RequiredPresent schema255 actual) : "checklist" ∈ actual := by
  apply h { name := "checklist", presence := .required, ty := (.reference "InputChecklist") }
  · simp [schema255]
  · rfl

-- method sendDice
def schema256 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "emoji", presence := .optional, ty := .str },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema256 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema256]
  · rfl

-- method sendMessageDraft
def schema257 : List Field := [
  { name := "chat_id", presence := .required, ty := .integer },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "draft_id", presence := .required, ty := .integer },
  { name := "text", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "can_stop", presence := .optional, ty := .bool },
  { name := "keep_on_stop", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema257 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := .integer }
  · simp [schema257]
  · rfl
example (actual : List String) (h : RequiredPresent schema257 actual) : "draft_id" ∈ actual := by
  apply h { name := "draft_id", presence := .required, ty := .integer }
  · simp [schema257]
  · rfl

-- method sendChatAction
def schema258 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "action", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema258 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema258]
  · rfl
example (actual : List String) (h : RequiredPresent schema258 actual) : "action" ∈ actual := by
  apply h { name := "action", presence := .required, ty := .str }
  · simp [schema258]
  · rfl

-- method setMessageReaction
def schema259 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "reaction", presence := .optional, ty := (.array (.reference "ReactionType")) },
  { name := "is_big", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema259 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema259]
  · rfl
example (actual : List String) (h : RequiredPresent schema259 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema259]
  · rfl

-- method getUserProfilePhotos
def schema260 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "offset", presence := .optional, ty := .integer },
  { name := "limit", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema260 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema260]
  · rfl

-- method getUserProfileAudios
def schema261 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "offset", presence := .optional, ty := .integer },
  { name := "limit", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema261 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema261]
  · rfl

-- method setUserEmojiStatus
def schema262 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "emoji_status_custom_emoji_id", presence := .optional, ty := .str },
  { name := "emoji_status_expiration_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema262 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema262]
  · rfl

-- method getFile
def schema263 : List Field := [
  { name := "file_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema263 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema263]
  · rfl

-- method banChatMember
def schema264 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer },
  { name := "until_date", presence := .optional, ty := .integer },
  { name := "revoke_messages", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema264 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema264]
  · rfl
example (actual : List String) (h : RequiredPresent schema264 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema264]
  · rfl

-- method unbanChatMember
def schema265 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer },
  { name := "only_if_banned", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema265 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema265]
  · rfl
example (actual : List String) (h : RequiredPresent schema265 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema265]
  · rfl

-- method restrictChatMember
def schema266 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer },
  { name := "permissions", presence := .required, ty := (.reference "ChatPermissions") },
  { name := "use_independent_chat_permissions", presence := .optional, ty := .bool },
  { name := "until_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema266 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema266]
  · rfl
example (actual : List String) (h : RequiredPresent schema266 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema266]
  · rfl
example (actual : List String) (h : RequiredPresent schema266 actual) : "permissions" ∈ actual := by
  apply h { name := "permissions", presence := .required, ty := (.reference "ChatPermissions") }
  · simp [schema266]
  · rfl

-- method promoteChatMember
def schema267 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer },
  { name := "is_anonymous", presence := .optional, ty := .bool },
  { name := "can_manage_chat", presence := .optional, ty := .bool },
  { name := "can_delete_messages", presence := .optional, ty := .bool },
  { name := "can_manage_video_chats", presence := .optional, ty := .bool },
  { name := "can_restrict_members", presence := .optional, ty := .bool },
  { name := "can_promote_members", presence := .optional, ty := .bool },
  { name := "can_change_info", presence := .optional, ty := .bool },
  { name := "can_invite_users", presence := .optional, ty := .bool },
  { name := "can_post_stories", presence := .optional, ty := .bool },
  { name := "can_edit_stories", presence := .optional, ty := .bool },
  { name := "can_delete_stories", presence := .optional, ty := .bool },
  { name := "can_post_messages", presence := .optional, ty := .bool },
  { name := "can_edit_messages", presence := .optional, ty := .bool },
  { name := "can_pin_messages", presence := .optional, ty := .bool },
  { name := "can_manage_topics", presence := .optional, ty := .bool },
  { name := "can_manage_direct_messages", presence := .optional, ty := .bool },
  { name := "can_manage_tags", presence := .optional, ty := .bool },
  { name := "can_send_welcome_messages", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema267 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema267]
  · rfl
example (actual : List String) (h : RequiredPresent schema267 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema267]
  · rfl

-- method setChatAdministratorCustomTitle
def schema268 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer },
  { name := "custom_title", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema268 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema268]
  · rfl
example (actual : List String) (h : RequiredPresent schema268 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema268]
  · rfl
example (actual : List String) (h : RequiredPresent schema268 actual) : "custom_title" ∈ actual := by
  apply h { name := "custom_title", presence := .required, ty := .str }
  · simp [schema268]
  · rfl

-- method setChatMemberTag
def schema269 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer },
  { name := "tag", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema269 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema269]
  · rfl
example (actual : List String) (h : RequiredPresent schema269 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema269]
  · rfl

-- method banChatSenderChat
def schema270 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "sender_chat_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema270 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema270]
  · rfl
example (actual : List String) (h : RequiredPresent schema270 actual) : "sender_chat_id" ∈ actual := by
  apply h { name := "sender_chat_id", presence := .required, ty := .integer }
  · simp [schema270]
  · rfl

-- method unbanChatSenderChat
def schema271 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "sender_chat_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema271 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema271]
  · rfl
example (actual : List String) (h : RequiredPresent schema271 actual) : "sender_chat_id" ∈ actual := by
  apply h { name := "sender_chat_id", presence := .required, ty := .integer }
  · simp [schema271]
  · rfl

-- method setChatPermissions
def schema272 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "permissions", presence := .required, ty := (.reference "ChatPermissions") },
  { name := "use_independent_chat_permissions", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema272 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema272]
  · rfl
example (actual : List String) (h : RequiredPresent schema272 actual) : "permissions" ∈ actual := by
  apply h { name := "permissions", presence := .required, ty := (.reference "ChatPermissions") }
  · simp [schema272]
  · rfl

-- method exportChatInviteLink
def schema273 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema273 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema273]
  · rfl

-- method createChatInviteLink
def schema274 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "name", presence := .optional, ty := .str },
  { name := "expire_date", presence := .optional, ty := .integer },
  { name := "member_limit", presence := .optional, ty := .integer },
  { name := "creates_join_request", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema274 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema274]
  · rfl

-- method editChatInviteLink
def schema275 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "invite_link", presence := .required, ty := .str },
  { name := "name", presence := .optional, ty := .str },
  { name := "expire_date", presence := .optional, ty := .integer },
  { name := "member_limit", presence := .optional, ty := .integer },
  { name := "creates_join_request", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema275 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema275]
  · rfl
example (actual : List String) (h : RequiredPresent schema275 actual) : "invite_link" ∈ actual := by
  apply h { name := "invite_link", presence := .required, ty := .str }
  · simp [schema275]
  · rfl

-- method createChatSubscriptionInviteLink
def schema276 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "name", presence := .optional, ty := .str },
  { name := "subscription_period", presence := .required, ty := .integer },
  { name := "subscription_price", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema276 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema276]
  · rfl
example (actual : List String) (h : RequiredPresent schema276 actual) : "subscription_period" ∈ actual := by
  apply h { name := "subscription_period", presence := .required, ty := .integer }
  · simp [schema276]
  · rfl
example (actual : List String) (h : RequiredPresent schema276 actual) : "subscription_price" ∈ actual := by
  apply h { name := "subscription_price", presence := .required, ty := .integer }
  · simp [schema276]
  · rfl

-- method editChatSubscriptionInviteLink
def schema277 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "invite_link", presence := .required, ty := .str },
  { name := "name", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema277 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema277]
  · rfl
example (actual : List String) (h : RequiredPresent schema277 actual) : "invite_link" ∈ actual := by
  apply h { name := "invite_link", presence := .required, ty := .str }
  · simp [schema277]
  · rfl

-- method revokeChatInviteLink
def schema278 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "invite_link", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema278 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema278]
  · rfl
example (actual : List String) (h : RequiredPresent schema278 actual) : "invite_link" ∈ actual := by
  apply h { name := "invite_link", presence := .required, ty := .str }
  · simp [schema278]
  · rfl

-- method approveChatJoinRequest
def schema279 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema279 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema279]
  · rfl
example (actual : List String) (h : RequiredPresent schema279 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema279]
  · rfl

-- method declineChatJoinRequest
def schema280 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema280 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema280]
  · rfl
example (actual : List String) (h : RequiredPresent schema280 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema280]
  · rfl

-- method answerChatJoinRequestQuery
def schema281 : List Field := [
  { name := "chat_join_request_query_id", presence := .required, ty := .str },
  { name := "result", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema281 actual) : "chat_join_request_query_id" ∈ actual := by
  apply h { name := "chat_join_request_query_id", presence := .required, ty := .str }
  · simp [schema281]
  · rfl
example (actual : List String) (h : RequiredPresent schema281 actual) : "result" ∈ actual := by
  apply h { name := "result", presence := .required, ty := .str }
  · simp [schema281]
  · rfl

-- method sendChatJoinRequestWebApp
def schema282 : List Field := [
  { name := "chat_join_request_query_id", presence := .required, ty := .str },
  { name := "web_app_url", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema282 actual) : "chat_join_request_query_id" ∈ actual := by
  apply h { name := "chat_join_request_query_id", presence := .required, ty := .str }
  · simp [schema282]
  · rfl
example (actual : List String) (h : RequiredPresent schema282 actual) : "web_app_url" ∈ actual := by
  apply h { name := "web_app_url", presence := .required, ty := .str }
  · simp [schema282]
  · rfl

-- method setChatPhoto
def schema283 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "photo", presence := .required, ty := (.reference "InputFile") }
]
example (actual : List String) (h : RequiredPresent schema283 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema283]
  · rfl
example (actual : List String) (h : RequiredPresent schema283 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.reference "InputFile") }
  · simp [schema283]
  · rfl

-- method deleteChatPhoto
def schema284 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema284 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema284]
  · rfl

-- method setChatTitle
def schema285 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "title", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema285 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema285]
  · rfl
example (actual : List String) (h : RequiredPresent schema285 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema285]
  · rfl

-- method setChatDescription
def schema286 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "description", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema286 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema286]
  · rfl

-- method pinChatMessage
def schema287 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "disable_notification", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema287 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema287]
  · rfl
example (actual : List String) (h : RequiredPresent schema287 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema287]
  · rfl

-- method unpinChatMessage
def schema288 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema288 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema288]
  · rfl

-- method unpinAllChatMessages
def schema289 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema289 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema289]
  · rfl

-- method leaveChat
def schema290 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema290 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema290]
  · rfl

-- method getChat
def schema291 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema291 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema291]
  · rfl

-- method getChatAdministrators
def schema292 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "return_bots", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema292 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema292]
  · rfl

-- method getChatMemberCount
def schema293 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema293 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema293]
  · rfl

-- method getChatMember
def schema294 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema294 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema294]
  · rfl
example (actual : List String) (h : RequiredPresent schema294 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema294]
  · rfl

-- method getUserPersonalChatMessages
def schema295 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "limit", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema295 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema295]
  · rfl
example (actual : List String) (h : RequiredPresent schema295 actual) : "limit" ∈ actual := by
  apply h { name := "limit", presence := .required, ty := .integer }
  · simp [schema295]
  · rfl

-- method setChatStickerSet
def schema296 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "sticker_set_name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema296 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema296]
  · rfl
example (actual : List String) (h : RequiredPresent schema296 actual) : "sticker_set_name" ∈ actual := by
  apply h { name := "sticker_set_name", presence := .required, ty := .str }
  · simp [schema296]
  · rfl

-- method deleteChatStickerSet
def schema297 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema297 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema297]
  · rfl

-- method createForumTopic
def schema298 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "name", presence := .required, ty := .str },
  { name := "icon_color", presence := .optional, ty := .integer },
  { name := "icon_custom_emoji_id", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema298 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema298]
  · rfl
example (actual : List String) (h : RequiredPresent schema298 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema298]
  · rfl

-- method editForumTopic
def schema299 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .required, ty := .integer },
  { name := "name", presence := .optional, ty := .str },
  { name := "icon_custom_emoji_id", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema299 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema299]
  · rfl
example (actual : List String) (h : RequiredPresent schema299 actual) : "message_thread_id" ∈ actual := by
  apply h { name := "message_thread_id", presence := .required, ty := .integer }
  · simp [schema299]
  · rfl

-- method closeForumTopic
def schema300 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema300 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema300]
  · rfl
example (actual : List String) (h : RequiredPresent schema300 actual) : "message_thread_id" ∈ actual := by
  apply h { name := "message_thread_id", presence := .required, ty := .integer }
  · simp [schema300]
  · rfl

-- method reopenForumTopic
def schema301 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema301 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema301]
  · rfl
example (actual : List String) (h : RequiredPresent schema301 actual) : "message_thread_id" ∈ actual := by
  apply h { name := "message_thread_id", presence := .required, ty := .integer }
  · simp [schema301]
  · rfl

-- method deleteForumTopic
def schema302 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema302 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema302]
  · rfl
example (actual : List String) (h : RequiredPresent schema302 actual) : "message_thread_id" ∈ actual := by
  apply h { name := "message_thread_id", presence := .required, ty := .integer }
  · simp [schema302]
  · rfl

-- method unpinAllForumTopicMessages
def schema303 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema303 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema303]
  · rfl
example (actual : List String) (h : RequiredPresent schema303 actual) : "message_thread_id" ∈ actual := by
  apply h { name := "message_thread_id", presence := .required, ty := .integer }
  · simp [schema303]
  · rfl

-- method editGeneralForumTopic
def schema304 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema304 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema304]
  · rfl
example (actual : List String) (h : RequiredPresent schema304 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema304]
  · rfl

-- method closeGeneralForumTopic
def schema305 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema305 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema305]
  · rfl

-- method reopenGeneralForumTopic
def schema306 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema306 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema306]
  · rfl

-- method hideGeneralForumTopic
def schema307 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema307 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema307]
  · rfl

-- method unhideGeneralForumTopic
def schema308 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema308 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema308]
  · rfl

-- method unpinAllGeneralForumTopicMessages
def schema309 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema309 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema309]
  · rfl

-- method answerCallbackQuery
def schema310 : List Field := [
  { name := "callback_query_id", presence := .required, ty := .str },
  { name := "text", presence := .optional, ty := .str },
  { name := "show_alert", presence := .optional, ty := .bool },
  { name := "url", presence := .optional, ty := .str },
  { name := "cache_time", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema310 actual) : "callback_query_id" ∈ actual := by
  apply h { name := "callback_query_id", presence := .required, ty := .str }
  · simp [schema310]
  · rfl

-- method answerWidgetQuery
def schema311 : List Field := [
  { name := "widget_query_id", presence := .required, ty := .str },
  { name := "data", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema311 actual) : "widget_query_id" ∈ actual := by
  apply h { name := "widget_query_id", presence := .required, ty := .str }
  · simp [schema311]
  · rfl

-- method answerGuestQuery
def schema312 : List Field := [
  { name := "guest_query_id", presence := .required, ty := .str },
  { name := "result", presence := .required, ty := (.reference "InlineQueryResult") }
]
example (actual : List String) (h : RequiredPresent schema312 actual) : "guest_query_id" ∈ actual := by
  apply h { name := "guest_query_id", presence := .required, ty := .str }
  · simp [schema312]
  · rfl
example (actual : List String) (h : RequiredPresent schema312 actual) : "result" ∈ actual := by
  apply h { name := "result", presence := .required, ty := (.reference "InlineQueryResult") }
  · simp [schema312]
  · rfl

-- method getUserChatBoosts
def schema313 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema313 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema313]
  · rfl
example (actual : List String) (h : RequiredPresent schema313 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema313]
  · rfl

-- method getBusinessConnection
def schema314 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema314 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema314]
  · rfl

-- method getManagedBotToken
def schema315 : List Field := [
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema315 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema315]
  · rfl

-- method replaceManagedBotToken
def schema316 : List Field := [
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema316 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema316]
  · rfl

-- method getManagedBotAccessSettings
def schema317 : List Field := [
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema317 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema317]
  · rfl

-- method setManagedBotAccessSettings
def schema318 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "is_access_restricted", presence := .required, ty := .bool },
  { name := "added_user_ids", presence := .optional, ty := (.array .integer) }
]
example (actual : List String) (h : RequiredPresent schema318 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema318]
  · rfl
example (actual : List String) (h : RequiredPresent schema318 actual) : "is_access_restricted" ∈ actual := by
  apply h { name := "is_access_restricted", presence := .required, ty := .bool }
  · simp [schema318]
  · rfl

-- method setMySettings
def schema319 : List Field := [
  { name := "supports_inline_queries", presence := .optional, ty := .bool },
  { name := "inline_query_placeholder", presence := .optional, ty := .str },
  { name := "needs_inline_query_location", presence := .optional, ty := .bool },
  { name := "inline_feedback_share_denominator", presence := .optional, ty := .integer },
  { name := "can_join_groups", presence := .optional, ty := .bool },
  { name := "can_read_all_group_messages", presence := .optional, ty := .bool },
  { name := "can_connect_to_business", presence := .optional, ty := .bool },
  { name := "can_manage_bots", presence := .optional, ty := .bool },
  { name := "supports_guest_queries", presence := .optional, ty := .bool },
  { name := "supports_join_request_queries", presence := .optional, ty := .bool },
  { name := "has_topics_enabled", presence := .optional, ty := .bool },
  { name := "allows_users_to_create_topics", presence := .optional, ty := .bool },
  { name := "has_topic_sidebar", presence := .optional, ty := .bool },
  { name := "can_communicate_with_bots", presence := .optional, ty := .bool },
  { name := "callback_query_mode", presence := .optional, ty := .str }
]

-- method setMyCommands
def schema320 : List Field := [
  { name := "commands", presence := .required, ty := (.array (.reference "BotCommand")) },
  { name := "scope", presence := .optional, ty := (.reference "BotCommandScope") },
  { name := "language_code", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema320 actual) : "commands" ∈ actual := by
  apply h { name := "commands", presence := .required, ty := (.array (.reference "BotCommand")) }
  · simp [schema320]
  · rfl

-- method deleteMyCommands
def schema321 : List Field := [
  { name := "scope", presence := .optional, ty := (.reference "BotCommandScope") },
  { name := "language_code", presence := .optional, ty := .str }
]

-- method getMyCommands
def schema322 : List Field := [
  { name := "scope", presence := .optional, ty := (.reference "BotCommandScope") },
  { name := "language_code", presence := .optional, ty := .str }
]

-- method setMyName
def schema323 : List Field := [
  { name := "name", presence := .optional, ty := .str },
  { name := "language_code", presence := .optional, ty := .str }
]

-- method getMyName
def schema324 : List Field := [
  { name := "language_code", presence := .optional, ty := .str }
]

-- method setMyDescription
def schema325 : List Field := [
  { name := "description", presence := .optional, ty := .str },
  { name := "language_code", presence := .optional, ty := .str }
]

-- method getMyDescription
def schema326 : List Field := [
  { name := "language_code", presence := .optional, ty := .str }
]

-- method setMyShortDescription
def schema327 : List Field := [
  { name := "short_description", presence := .optional, ty := .str },
  { name := "language_code", presence := .optional, ty := .str }
]

-- method getMyShortDescription
def schema328 : List Field := [
  { name := "language_code", presence := .optional, ty := .str }
]

-- method setMyProfilePhoto
def schema329 : List Field := [
  { name := "photo", presence := .required, ty := (.reference "InputProfilePhoto") }
]
example (actual : List String) (h : RequiredPresent schema329 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.reference "InputProfilePhoto") }
  · simp [schema329]
  · rfl

-- method setChatMenuButton
def schema330 : List Field := [
  { name := "chat_id", presence := .optional, ty := .integer },
  { name := "menu_button", presence := .optional, ty := (.reference "MenuButton") }
]

-- method getChatMenuButton
def schema331 : List Field := [
  { name := "chat_id", presence := .optional, ty := .integer }
]

-- method setMyDefaultAdministratorRights
def schema332 : List Field := [
  { name := "rights", presence := .optional, ty := (.reference "ChatAdministratorRights") },
  { name := "for_channels", presence := .optional, ty := .bool }
]

-- method getMyDefaultAdministratorRights
def schema333 : List Field := [
  { name := "for_channels", presence := .optional, ty := .bool }
]

-- method sendGift
def schema334 : List Field := [
  { name := "user_id", presence := .optional, ty := .integer },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "gift_id", presence := .required, ty := .str },
  { name := "pay_for_upgrade", presence := .optional, ty := .bool },
  { name := "text", presence := .optional, ty := .str },
  { name := "text_parse_mode", presence := .optional, ty := .str },
  { name := "text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) }
]
example (actual : List String) (h : RequiredPresent schema334 actual) : "gift_id" ∈ actual := by
  apply h { name := "gift_id", presence := .required, ty := .str }
  · simp [schema334]
  · rfl

-- method giftPremiumSubscription
def schema335 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "month_count", presence := .required, ty := .integer },
  { name := "star_count", presence := .required, ty := .integer },
  { name := "text", presence := .optional, ty := .str },
  { name := "text_parse_mode", presence := .optional, ty := .str },
  { name := "text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) }
]
example (actual : List String) (h : RequiredPresent schema335 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema335]
  · rfl
example (actual : List String) (h : RequiredPresent schema335 actual) : "month_count" ∈ actual := by
  apply h { name := "month_count", presence := .required, ty := .integer }
  · simp [schema335]
  · rfl
example (actual : List String) (h : RequiredPresent schema335 actual) : "star_count" ∈ actual := by
  apply h { name := "star_count", presence := .required, ty := .integer }
  · simp [schema335]
  · rfl

-- method verifyUser
def schema336 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "custom_description", presence := .optional, ty := .str },
  { name := "custom_description_parse_mode", presence := .optional, ty := .str },
  { name := "custom_description_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) }
]
example (actual : List String) (h : RequiredPresent schema336 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema336]
  · rfl

-- method verifyChat
def schema337 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "custom_description", presence := .optional, ty := .str },
  { name := "custom_description_parse_mode", presence := .optional, ty := .str },
  { name := "custom_description_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) }
]
example (actual : List String) (h : RequiredPresent schema337 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema337]
  · rfl

-- method removeUserVerification
def schema338 : List Field := [
  { name := "user_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema338 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema338]
  · rfl

-- method removeChatVerification
def schema339 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
]
example (actual : List String) (h : RequiredPresent schema339 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema339]
  · rfl

-- method readBusinessMessage
def schema340 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "chat_id", presence := .required, ty := .integer },
  { name := "message_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema340 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema340]
  · rfl
example (actual : List String) (h : RequiredPresent schema340 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := .integer }
  · simp [schema340]
  · rfl
example (actual : List String) (h : RequiredPresent schema340 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema340]
  · rfl

-- method deleteBusinessMessages
def schema341 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "message_ids", presence := .required, ty := (.array .integer) }
]
example (actual : List String) (h : RequiredPresent schema341 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema341]
  · rfl
example (actual : List String) (h : RequiredPresent schema341 actual) : "message_ids" ∈ actual := by
  apply h { name := "message_ids", presence := .required, ty := (.array .integer) }
  · simp [schema341]
  · rfl

-- method setBusinessAccountName
def schema342 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "first_name", presence := .required, ty := .str },
  { name := "last_name", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema342 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema342]
  · rfl
example (actual : List String) (h : RequiredPresent schema342 actual) : "first_name" ∈ actual := by
  apply h { name := "first_name", presence := .required, ty := .str }
  · simp [schema342]
  · rfl

-- method setBusinessAccountUsername
def schema343 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "username", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema343 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema343]
  · rfl

-- method setBusinessAccountBio
def schema344 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "bio", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema344 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema344]
  · rfl

-- method setBusinessAccountProfilePhoto
def schema345 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := (.reference "InputProfilePhoto") },
  { name := "is_public", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema345 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema345]
  · rfl
example (actual : List String) (h : RequiredPresent schema345 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.reference "InputProfilePhoto") }
  · simp [schema345]
  · rfl

-- method removeBusinessAccountProfilePhoto
def schema346 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "is_public", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema346 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema346]
  · rfl

-- method setBusinessAccountGiftSettings
def schema347 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "show_gift_button", presence := .required, ty := .bool },
  { name := "accepted_gift_types", presence := .required, ty := (.reference "AcceptedGiftTypes") }
]
example (actual : List String) (h : RequiredPresent schema347 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema347]
  · rfl
example (actual : List String) (h : RequiredPresent schema347 actual) : "show_gift_button" ∈ actual := by
  apply h { name := "show_gift_button", presence := .required, ty := .bool }
  · simp [schema347]
  · rfl
example (actual : List String) (h : RequiredPresent schema347 actual) : "accepted_gift_types" ∈ actual := by
  apply h { name := "accepted_gift_types", presence := .required, ty := (.reference "AcceptedGiftTypes") }
  · simp [schema347]
  · rfl

-- method getBusinessAccountStarBalance
def schema348 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema348 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema348]
  · rfl

-- method transferBusinessAccountStars
def schema349 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "star_count", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema349 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema349]
  · rfl
example (actual : List String) (h : RequiredPresent schema349 actual) : "star_count" ∈ actual := by
  apply h { name := "star_count", presence := .required, ty := .integer }
  · simp [schema349]
  · rfl

-- method getBusinessAccountGifts
def schema350 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "exclude_unsaved", presence := .optional, ty := .bool },
  { name := "exclude_saved", presence := .optional, ty := .bool },
  { name := "exclude_unlimited", presence := .optional, ty := .bool },
  { name := "exclude_limited_upgradable", presence := .optional, ty := .bool },
  { name := "exclude_limited_non_upgradable", presence := .optional, ty := .bool },
  { name := "exclude_unique", presence := .optional, ty := .bool },
  { name := "exclude_from_blockchain", presence := .optional, ty := .bool },
  { name := "sort_by_price", presence := .optional, ty := .bool },
  { name := "offset", presence := .optional, ty := .str },
  { name := "limit", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema350 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema350]
  · rfl

-- method getUserGifts
def schema351 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "exclude_unlimited", presence := .optional, ty := .bool },
  { name := "exclude_limited_upgradable", presence := .optional, ty := .bool },
  { name := "exclude_limited_non_upgradable", presence := .optional, ty := .bool },
  { name := "exclude_from_blockchain", presence := .optional, ty := .bool },
  { name := "exclude_unique", presence := .optional, ty := .bool },
  { name := "sort_by_price", presence := .optional, ty := .bool },
  { name := "offset", presence := .optional, ty := .str },
  { name := "limit", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema351 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema351]
  · rfl

-- method getChatGifts
def schema352 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "exclude_unsaved", presence := .optional, ty := .bool },
  { name := "exclude_saved", presence := .optional, ty := .bool },
  { name := "exclude_unlimited", presence := .optional, ty := .bool },
  { name := "exclude_limited_upgradable", presence := .optional, ty := .bool },
  { name := "exclude_limited_non_upgradable", presence := .optional, ty := .bool },
  { name := "exclude_from_blockchain", presence := .optional, ty := .bool },
  { name := "exclude_unique", presence := .optional, ty := .bool },
  { name := "sort_by_price", presence := .optional, ty := .bool },
  { name := "offset", presence := .optional, ty := .str },
  { name := "limit", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema352 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema352]
  · rfl

-- method getUniqueGift
def schema353 : List Field := [
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema353 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema353]
  · rfl

-- method convertGiftToStars
def schema354 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "owned_gift_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema354 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema354]
  · rfl
example (actual : List String) (h : RequiredPresent schema354 actual) : "owned_gift_id" ∈ actual := by
  apply h { name := "owned_gift_id", presence := .required, ty := .str }
  · simp [schema354]
  · rfl

-- method upgradeGift
def schema355 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "owned_gift_id", presence := .required, ty := .str },
  { name := "keep_original_details", presence := .optional, ty := .bool },
  { name := "star_count", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema355 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema355]
  · rfl
example (actual : List String) (h : RequiredPresent schema355 actual) : "owned_gift_id" ∈ actual := by
  apply h { name := "owned_gift_id", presence := .required, ty := .str }
  · simp [schema355]
  · rfl

-- method transferGift
def schema356 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "owned_gift_id", presence := .required, ty := .str },
  { name := "new_owner_chat_id", presence := .required, ty := .integer },
  { name := "star_count", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema356 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema356]
  · rfl
example (actual : List String) (h : RequiredPresent schema356 actual) : "owned_gift_id" ∈ actual := by
  apply h { name := "owned_gift_id", presence := .required, ty := .str }
  · simp [schema356]
  · rfl
example (actual : List String) (h : RequiredPresent schema356 actual) : "new_owner_chat_id" ∈ actual := by
  apply h { name := "new_owner_chat_id", presence := .required, ty := .integer }
  · simp [schema356]
  · rfl

-- method deleteBusinessAccountGift
def schema357 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "owned_gift_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema357 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema357]
  · rfl
example (actual : List String) (h : RequiredPresent schema357 actual) : "owned_gift_id" ∈ actual := by
  apply h { name := "owned_gift_id", presence := .required, ty := .str }
  · simp [schema357]
  · rfl

-- method postStory
def schema358 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "content", presence := .required, ty := (.reference "InputStoryContent") },
  { name := "active_period", presence := .required, ty := .integer },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "areas", presence := .optional, ty := (.array (.reference "StoryArea")) },
  { name := "post_to_chat_page", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema358 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema358]
  · rfl
example (actual : List String) (h : RequiredPresent schema358 actual) : "content" ∈ actual := by
  apply h { name := "content", presence := .required, ty := (.reference "InputStoryContent") }
  · simp [schema358]
  · rfl
example (actual : List String) (h : RequiredPresent schema358 actual) : "active_period" ∈ actual := by
  apply h { name := "active_period", presence := .required, ty := .integer }
  · simp [schema358]
  · rfl

-- method repostStory
def schema359 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "from_chat_id", presence := .required, ty := .integer },
  { name := "from_story_id", presence := .required, ty := .integer },
  { name := "active_period", presence := .required, ty := .integer },
  { name := "post_to_chat_page", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema359 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema359]
  · rfl
example (actual : List String) (h : RequiredPresent schema359 actual) : "from_chat_id" ∈ actual := by
  apply h { name := "from_chat_id", presence := .required, ty := .integer }
  · simp [schema359]
  · rfl
example (actual : List String) (h : RequiredPresent schema359 actual) : "from_story_id" ∈ actual := by
  apply h { name := "from_story_id", presence := .required, ty := .integer }
  · simp [schema359]
  · rfl
example (actual : List String) (h : RequiredPresent schema359 actual) : "active_period" ∈ actual := by
  apply h { name := "active_period", presence := .required, ty := .integer }
  · simp [schema359]
  · rfl

-- method editStory
def schema360 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "story_id", presence := .required, ty := .integer },
  { name := "content", presence := .required, ty := (.reference "InputStoryContent") },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "areas", presence := .optional, ty := (.array (.reference "StoryArea")) }
]
example (actual : List String) (h : RequiredPresent schema360 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema360]
  · rfl
example (actual : List String) (h : RequiredPresent schema360 actual) : "story_id" ∈ actual := by
  apply h { name := "story_id", presence := .required, ty := .integer }
  · simp [schema360]
  · rfl
example (actual : List String) (h : RequiredPresent schema360 actual) : "content" ∈ actual := by
  apply h { name := "content", presence := .required, ty := (.reference "InputStoryContent") }
  · simp [schema360]
  · rfl

-- method deleteStory
def schema361 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "story_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema361 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema361]
  · rfl
example (actual : List String) (h : RequiredPresent schema361 actual) : "story_id" ∈ actual := by
  apply h { name := "story_id", presence := .required, ty := .integer }
  · simp [schema361]
  · rfl

-- method answerWebAppQuery
def schema362 : List Field := [
  { name := "web_app_query_id", presence := .required, ty := .str },
  { name := "result", presence := .required, ty := (.reference "InlineQueryResult") }
]
example (actual : List String) (h : RequiredPresent schema362 actual) : "web_app_query_id" ∈ actual := by
  apply h { name := "web_app_query_id", presence := .required, ty := .str }
  · simp [schema362]
  · rfl
example (actual : List String) (h : RequiredPresent schema362 actual) : "result" ∈ actual := by
  apply h { name := "result", presence := .required, ty := (.reference "InlineQueryResult") }
  · simp [schema362]
  · rfl

-- method savePreparedInlineMessage
def schema363 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "result", presence := .required, ty := (.reference "InlineQueryResult") },
  { name := "allow_user_chats", presence := .optional, ty := .bool },
  { name := "allow_bot_chats", presence := .optional, ty := .bool },
  { name := "allow_group_chats", presence := .optional, ty := .bool },
  { name := "allow_channel_chats", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema363 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema363]
  · rfl
example (actual : List String) (h : RequiredPresent schema363 actual) : "result" ∈ actual := by
  apply h { name := "result", presence := .required, ty := (.reference "InlineQueryResult") }
  · simp [schema363]
  · rfl

-- method savePreparedKeyboardButton
def schema364 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "button", presence := .required, ty := (.reference "KeyboardButton") }
]
example (actual : List String) (h : RequiredPresent schema364 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema364]
  · rfl
example (actual : List String) (h : RequiredPresent schema364 actual) : "button" ∈ actual := by
  apply h { name := "button", presence := .required, ty := (.reference "KeyboardButton") }
  · simp [schema364]
  · rfl

-- method editMessageText
def schema365 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "text", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "link_preview_options", presence := .optional, ty := (.reference "LinkPreviewOptions") },
  { name := "rich_message", presence := .optional, ty := (.reference "InputRichMessage") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]

-- method editMessageCaption
def schema366 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]

-- method editMessageMedia
def schema367 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "media", presence := .required, ty := (.reference "InputMedia") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema367 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := (.reference "InputMedia") }
  · simp [schema367]
  · rfl

-- method editMessageLiveLocation
def schema368 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "live_period", presence := .optional, ty := .integer },
  { name := "horizontal_accuracy", presence := .optional, ty := .number },
  { name := "heading", presence := .optional, ty := .integer },
  { name := "proximity_alert_radius", presence := .optional, ty := .integer },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema368 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema368]
  · rfl
example (actual : List String) (h : RequiredPresent schema368 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema368]
  · rfl

-- method stopMessageLiveLocation
def schema369 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]

-- method editMessageChecklist
def schema370 : List Field := [
  { name := "business_connection_id", presence := .required, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "checklist", presence := .required, ty := (.reference "InputChecklist") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema370 actual) : "business_connection_id" ∈ actual := by
  apply h { name := "business_connection_id", presence := .required, ty := .str }
  · simp [schema370]
  · rfl
example (actual : List String) (h : RequiredPresent schema370 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema370]
  · rfl
example (actual : List String) (h : RequiredPresent schema370 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema370]
  · rfl
example (actual : List String) (h : RequiredPresent schema370 actual) : "checklist" ∈ actual := by
  apply h { name := "checklist", presence := .required, ty := (.reference "InputChecklist") }
  · simp [schema370]
  · rfl

-- method editMessageWidgetData
def schema371 : List Field := [
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "public_data", presence := .optional, ty := .str },
  { name := "chat_data", presence := .optional, ty := .str }
]

-- method editSharedWidgetData
def schema372 : List Field := [
  { name := "widget_id", presence := .required, ty := .str },
  { name := "public_data", presence := .required, ty := .str },
  { name := "cache_time", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema372 actual) : "widget_id" ∈ actual := by
  apply h { name := "widget_id", presence := .required, ty := .str }
  · simp [schema372]
  · rfl
example (actual : List String) (h : RequiredPresent schema372 actual) : "public_data" ∈ actual := by
  apply h { name := "public_data", presence := .required, ty := .str }
  · simp [schema372]
  · rfl

-- method editMessageReplyMarkup
def schema373 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]

-- method stopPoll
def schema374 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema374 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema374]
  · rfl
example (actual : List String) (h : RequiredPresent schema374 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema374]
  · rfl

-- method editEphemeralMessageText
def schema375 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "receiver_user_id", presence := .required, ty := .integer },
  { name := "ephemeral_message_id", presence := .required, ty := .integer },
  { name := "text", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "rich_message", presence := .optional, ty := (.reference "InputRichMessage") },
  { name := "link_preview_options", presence := .optional, ty := (.reference "LinkPreviewOptions") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema375 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema375]
  · rfl
example (actual : List String) (h : RequiredPresent schema375 actual) : "receiver_user_id" ∈ actual := by
  apply h { name := "receiver_user_id", presence := .required, ty := .integer }
  · simp [schema375]
  · rfl
example (actual : List String) (h : RequiredPresent schema375 actual) : "ephemeral_message_id" ∈ actual := by
  apply h { name := "ephemeral_message_id", presence := .required, ty := .integer }
  · simp [schema375]
  · rfl

-- method editEphemeralMessageMedia
def schema376 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "receiver_user_id", presence := .required, ty := .integer },
  { name := "ephemeral_message_id", presence := .required, ty := .integer },
  { name := "media", presence := .required, ty := (.reference "InputMedia") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema376 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema376]
  · rfl
example (actual : List String) (h : RequiredPresent schema376 actual) : "receiver_user_id" ∈ actual := by
  apply h { name := "receiver_user_id", presence := .required, ty := .integer }
  · simp [schema376]
  · rfl
example (actual : List String) (h : RequiredPresent schema376 actual) : "ephemeral_message_id" ∈ actual := by
  apply h { name := "ephemeral_message_id", presence := .required, ty := .integer }
  · simp [schema376]
  · rfl
example (actual : List String) (h : RequiredPresent schema376 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := (.reference "InputMedia") }
  · simp [schema376]
  · rfl

-- method editEphemeralMessageCaption
def schema377 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "receiver_user_id", presence := .required, ty := .integer },
  { name := "ephemeral_message_id", presence := .required, ty := .integer },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema377 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema377]
  · rfl
example (actual : List String) (h : RequiredPresent schema377 actual) : "receiver_user_id" ∈ actual := by
  apply h { name := "receiver_user_id", presence := .required, ty := .integer }
  · simp [schema377]
  · rfl
example (actual : List String) (h : RequiredPresent schema377 actual) : "ephemeral_message_id" ∈ actual := by
  apply h { name := "ephemeral_message_id", presence := .required, ty := .integer }
  · simp [schema377]
  · rfl

-- method editEphemeralMessageReplyMarkup
def schema378 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "receiver_user_id", presence := .required, ty := .integer },
  { name := "ephemeral_message_id", presence := .required, ty := .integer },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema378 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema378]
  · rfl
example (actual : List String) (h : RequiredPresent schema378 actual) : "receiver_user_id" ∈ actual := by
  apply h { name := "receiver_user_id", presence := .required, ty := .integer }
  · simp [schema378]
  · rfl
example (actual : List String) (h : RequiredPresent schema378 actual) : "ephemeral_message_id" ∈ actual := by
  apply h { name := "ephemeral_message_id", presence := .required, ty := .integer }
  · simp [schema378]
  · rfl

-- method approveSuggestedPost
def schema379 : List Field := [
  { name := "chat_id", presence := .required, ty := .integer },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "send_date", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema379 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := .integer }
  · simp [schema379]
  · rfl
example (actual : List String) (h : RequiredPresent schema379 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema379]
  · rfl

-- method declineSuggestedPost
def schema380 : List Field := [
  { name := "chat_id", presence := .required, ty := .integer },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "comment", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema380 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := .integer }
  · simp [schema380]
  · rfl
example (actual : List String) (h : RequiredPresent schema380 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema380]
  · rfl

-- method deleteMessage
def schema381 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema381 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema381]
  · rfl
example (actual : List String) (h : RequiredPresent schema381 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema381]
  · rfl

-- method deleteMessages
def schema382 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_ids", presence := .required, ty := (.array .integer) }
]
example (actual : List String) (h : RequiredPresent schema382 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema382]
  · rfl
example (actual : List String) (h : RequiredPresent schema382 actual) : "message_ids" ∈ actual := by
  apply h { name := "message_ids", presence := .required, ty := (.array .integer) }
  · simp [schema382]
  · rfl

-- method deleteEphemeralMessage
def schema383 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "receiver_user_id", presence := .required, ty := .integer },
  { name := "ephemeral_message_id", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema383 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema383]
  · rfl
example (actual : List String) (h : RequiredPresent schema383 actual) : "receiver_user_id" ∈ actual := by
  apply h { name := "receiver_user_id", presence := .required, ty := .integer }
  · simp [schema383]
  · rfl
example (actual : List String) (h : RequiredPresent schema383 actual) : "ephemeral_message_id" ∈ actual := by
  apply h { name := "ephemeral_message_id", presence := .required, ty := .integer }
  · simp [schema383]
  · rfl

-- method deleteMessageReaction
def schema384 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_id", presence := .required, ty := .integer },
  { name := "user_id", presence := .optional, ty := .integer },
  { name := "actor_chat_id", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema384 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema384]
  · rfl
example (actual : List String) (h : RequiredPresent schema384 actual) : "message_id" ∈ actual := by
  apply h { name := "message_id", presence := .required, ty := .integer }
  · simp [schema384]
  · rfl

-- method deleteAllMessageReactions
def schema385 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "user_id", presence := .optional, ty := .integer },
  { name := "actor_chat_id", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema385 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema385]
  · rfl

-- object Sticker
def schema386 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "width", presence := .required, ty := .integer },
  { name := "height", presence := .required, ty := .integer },
  { name := "is_animated", presence := .required, ty := .bool },
  { name := "is_video", presence := .required, ty := .bool },
  { name := "thumbnail", presence := .optional, ty := (.reference "PhotoSize") },
  { name := "emoji", presence := .optional, ty := .str },
  { name := "set_name", presence := .optional, ty := .str },
  { name := "premium_animation", presence := .optional, ty := (.reference "File") },
  { name := "mask_position", presence := .optional, ty := (.reference "MaskPosition") },
  { name := "custom_emoji_id", presence := .optional, ty := .str },
  { name := "needs_repainting", presence := .optional, ty := .trueOnly },
  { name := "file_size", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema386 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema386]
  · rfl
example (actual : List String) (h : RequiredPresent schema386 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema386]
  · rfl
example (actual : List String) (h : RequiredPresent schema386 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema386]
  · rfl
example (actual : List String) (h : RequiredPresent schema386 actual) : "width" ∈ actual := by
  apply h { name := "width", presence := .required, ty := .integer }
  · simp [schema386]
  · rfl
example (actual : List String) (h : RequiredPresent schema386 actual) : "height" ∈ actual := by
  apply h { name := "height", presence := .required, ty := .integer }
  · simp [schema386]
  · rfl
example (actual : List String) (h : RequiredPresent schema386 actual) : "is_animated" ∈ actual := by
  apply h { name := "is_animated", presence := .required, ty := .bool }
  · simp [schema386]
  · rfl
example (actual : List String) (h : RequiredPresent schema386 actual) : "is_video" ∈ actual := by
  apply h { name := "is_video", presence := .required, ty := .bool }
  · simp [schema386]
  · rfl

-- object StickerSet
def schema387 : List Field := [
  { name := "name", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "sticker_type", presence := .required, ty := .str },
  { name := "stickers", presence := .required, ty := (.array (.reference "Sticker")) },
  { name := "thumbnail", presence := .optional, ty := (.reference "PhotoSize") }
]
example (actual : List String) (h : RequiredPresent schema387 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema387]
  · rfl
example (actual : List String) (h : RequiredPresent schema387 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema387]
  · rfl
example (actual : List String) (h : RequiredPresent schema387 actual) : "sticker_type" ∈ actual := by
  apply h { name := "sticker_type", presence := .required, ty := .str }
  · simp [schema387]
  · rfl
example (actual : List String) (h : RequiredPresent schema387 actual) : "stickers" ∈ actual := by
  apply h { name := "stickers", presence := .required, ty := (.array (.reference "Sticker")) }
  · simp [schema387]
  · rfl

-- object MaskPosition
def schema388 : List Field := [
  { name := "point", presence := .required, ty := .str },
  { name := "x_shift", presence := .required, ty := .number },
  { name := "y_shift", presence := .required, ty := .number },
  { name := "scale", presence := .required, ty := .number }
]
example (actual : List String) (h : RequiredPresent schema388 actual) : "point" ∈ actual := by
  apply h { name := "point", presence := .required, ty := .str }
  · simp [schema388]
  · rfl
example (actual : List String) (h : RequiredPresent schema388 actual) : "x_shift" ∈ actual := by
  apply h { name := "x_shift", presence := .required, ty := .number }
  · simp [schema388]
  · rfl
example (actual : List String) (h : RequiredPresent schema388 actual) : "y_shift" ∈ actual := by
  apply h { name := "y_shift", presence := .required, ty := .number }
  · simp [schema388]
  · rfl
example (actual : List String) (h : RequiredPresent schema388 actual) : "scale" ∈ actual := by
  apply h { name := "scale", presence := .required, ty := .number }
  · simp [schema388]
  · rfl

-- object InputSticker
def schema389 : List Field := [
  { name := "sticker", presence := .required, ty := .str },
  { name := "format", presence := .required, ty := .str },
  { name := "emoji_list", presence := .required, ty := (.array .str) },
  { name := "mask_position", presence := .optional, ty := (.reference "MaskPosition") },
  { name := "keywords", presence := .optional, ty := (.array .str) }
]
example (actual : List String) (h : RequiredPresent schema389 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := .str }
  · simp [schema389]
  · rfl
example (actual : List String) (h : RequiredPresent schema389 actual) : "format" ∈ actual := by
  apply h { name := "format", presence := .required, ty := .str }
  · simp [schema389]
  · rfl
example (actual : List String) (h : RequiredPresent schema389 actual) : "emoji_list" ∈ actual := by
  apply h { name := "emoji_list", presence := .required, ty := (.array .str) }
  · simp [schema389]
  · rfl

-- method sendSticker
def schema390 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "sticker", presence := .required, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "emoji", presence := .optional, ty := .str },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema390 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := (.union [(.reference "InputFile"), .str]) }
  · simp [schema390]
  · rfl

-- method getStickerSet
def schema391 : List Field := [
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema391 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema391]
  · rfl

-- method getCustomEmojiStickers
def schema392 : List Field := [
  { name := "custom_emoji_ids", presence := .required, ty := (.array .str) }
]
example (actual : List String) (h : RequiredPresent schema392 actual) : "custom_emoji_ids" ∈ actual := by
  apply h { name := "custom_emoji_ids", presence := .required, ty := (.array .str) }
  · simp [schema392]
  · rfl

-- method uploadStickerFile
def schema393 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "sticker", presence := .required, ty := (.reference "InputFile") },
  { name := "sticker_format", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema393 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema393]
  · rfl
example (actual : List String) (h : RequiredPresent schema393 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := (.reference "InputFile") }
  · simp [schema393]
  · rfl
example (actual : List String) (h : RequiredPresent schema393 actual) : "sticker_format" ∈ actual := by
  apply h { name := "sticker_format", presence := .required, ty := .str }
  · simp [schema393]
  · rfl

-- method createNewStickerSet
def schema394 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "name", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "stickers", presence := .required, ty := (.array (.reference "InputSticker")) },
  { name := "sticker_type", presence := .optional, ty := .str },
  { name := "needs_repainting", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema394 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema394]
  · rfl
example (actual : List String) (h : RequiredPresent schema394 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema394]
  · rfl
example (actual : List String) (h : RequiredPresent schema394 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema394]
  · rfl
example (actual : List String) (h : RequiredPresent schema394 actual) : "stickers" ∈ actual := by
  apply h { name := "stickers", presence := .required, ty := (.array (.reference "InputSticker")) }
  · simp [schema394]
  · rfl

-- method addStickerToSet
def schema395 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "name", presence := .required, ty := .str },
  { name := "sticker", presence := .required, ty := (.reference "InputSticker") }
]
example (actual : List String) (h : RequiredPresent schema395 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema395]
  · rfl
example (actual : List String) (h : RequiredPresent schema395 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema395]
  · rfl
example (actual : List String) (h : RequiredPresent schema395 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := (.reference "InputSticker") }
  · simp [schema395]
  · rfl

-- method setStickerPositionInSet
def schema396 : List Field := [
  { name := "sticker", presence := .required, ty := .str },
  { name := "position", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema396 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := .str }
  · simp [schema396]
  · rfl
example (actual : List String) (h : RequiredPresent schema396 actual) : "position" ∈ actual := by
  apply h { name := "position", presence := .required, ty := .integer }
  · simp [schema396]
  · rfl

-- method deleteStickerFromSet
def schema397 : List Field := [
  { name := "sticker", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema397 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := .str }
  · simp [schema397]
  · rfl

-- method replaceStickerInSet
def schema398 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "name", presence := .required, ty := .str },
  { name := "old_sticker", presence := .required, ty := .str },
  { name := "sticker", presence := .required, ty := (.reference "InputSticker") }
]
example (actual : List String) (h : RequiredPresent schema398 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema398]
  · rfl
example (actual : List String) (h : RequiredPresent schema398 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema398]
  · rfl
example (actual : List String) (h : RequiredPresent schema398 actual) : "old_sticker" ∈ actual := by
  apply h { name := "old_sticker", presence := .required, ty := .str }
  · simp [schema398]
  · rfl
example (actual : List String) (h : RequiredPresent schema398 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := (.reference "InputSticker") }
  · simp [schema398]
  · rfl

-- method setStickerEmojiList
def schema399 : List Field := [
  { name := "sticker", presence := .required, ty := .str },
  { name := "emoji_list", presence := .required, ty := (.array .str) }
]
example (actual : List String) (h : RequiredPresent schema399 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := .str }
  · simp [schema399]
  · rfl
example (actual : List String) (h : RequiredPresent schema399 actual) : "emoji_list" ∈ actual := by
  apply h { name := "emoji_list", presence := .required, ty := (.array .str) }
  · simp [schema399]
  · rfl

-- method setStickerKeywords
def schema400 : List Field := [
  { name := "sticker", presence := .required, ty := .str },
  { name := "keywords", presence := .optional, ty := (.array .str) }
]
example (actual : List String) (h : RequiredPresent schema400 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := .str }
  · simp [schema400]
  · rfl

-- method setStickerMaskPosition
def schema401 : List Field := [
  { name := "sticker", presence := .required, ty := .str },
  { name := "mask_position", presence := .optional, ty := (.reference "MaskPosition") }
]
example (actual : List String) (h : RequiredPresent schema401 actual) : "sticker" ∈ actual := by
  apply h { name := "sticker", presence := .required, ty := .str }
  · simp [schema401]
  · rfl

-- method setStickerSetTitle
def schema402 : List Field := [
  { name := "name", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema402 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema402]
  · rfl
example (actual : List String) (h : RequiredPresent schema402 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema402]
  · rfl

-- method setStickerSetThumbnail
def schema403 : List Field := [
  { name := "name", presence := .required, ty := .str },
  { name := "user_id", presence := .required, ty := .integer },
  { name := "thumbnail", presence := .optional, ty := (.union [(.reference "InputFile"), .str]) },
  { name := "format", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema403 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema403]
  · rfl
example (actual : List String) (h : RequiredPresent schema403 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema403]
  · rfl
example (actual : List String) (h : RequiredPresent schema403 actual) : "format" ∈ actual := by
  apply h { name := "format", presence := .required, ty := .str }
  · simp [schema403]
  · rfl

-- method setCustomEmojiStickerSetThumbnail
def schema404 : List Field := [
  { name := "name", presence := .required, ty := .str },
  { name := "custom_emoji_id", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema404 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema404]
  · rfl

-- method deleteStickerSet
def schema405 : List Field := [
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema405 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema405]
  · rfl

-- object RichMessage
def schema406 : List Field := [
  { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) },
  { name := "is_rtl", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema406 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) }
  · simp [schema406]
  · rfl

-- object InputRichMessage
def schema407 : List Field := [
  { name := "blocks", presence := .optional, ty := (.array (.reference "InputRichBlock")) },
  { name := "html", presence := .optional, ty := .str },
  { name := "markdown", presence := .optional, ty := .str },
  { name := "media", presence := .optional, ty := (.array (.reference "InputRichMessageMedia")) },
  { name := "is_rtl", presence := .optional, ty := .bool },
  { name := "skip_entity_detection", presence := .optional, ty := .bool }
]

-- object InputRichMessageMedia
def schema408 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "media", presence := .required, ty := (.union [(.reference "InputMediaAnimation"), (.reference "InputMediaAudio"), (.reference "InputMediaDocument"), (.reference "InputMediaPhoto"), (.reference "InputMediaVideo"), (.reference "InputMediaVoiceNote")]) }
]
example (actual : List String) (h : RequiredPresent schema408 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema408]
  · rfl
example (actual : List String) (h : RequiredPresent schema408 actual) : "media" ∈ actual := by
  apply h { name := "media", presence := .required, ty := (.union [(.reference "InputMediaAnimation"), (.reference "InputMediaAudio"), (.reference "InputMediaDocument"), (.reference "InputMediaPhoto"), (.reference "InputMediaVideo"), (.reference "InputMediaVoiceNote")]) }
  · simp [schema408]
  · rfl

-- method sendRichMessage
def schema409 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .optional, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "ephemeral_message_parameters", presence := .optional, ty := (.reference "EphemeralMessageParameters") },
  { name := "rich_message", presence := .required, ty := (.reference "InputRichMessage") },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.union [(.reference "InlineKeyboardMarkup"), (.reference "ReplyKeyboardMarkup"), (.reference "ReplyKeyboardRemove"), (.reference "ForceReply")]) }
]
example (actual : List String) (h : RequiredPresent schema409 actual) : "rich_message" ∈ actual := by
  apply h { name := "rich_message", presence := .required, ty := (.reference "InputRichMessage") }
  · simp [schema409]
  · rfl

-- method sendRichMessageDraft
def schema410 : List Field := [
  { name := "chat_id", presence := .required, ty := .integer },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "draft_id", presence := .required, ty := .integer },
  { name := "rich_message", presence := .required, ty := (.reference "InputRichMessage") },
  { name := "can_stop", presence := .optional, ty := .bool },
  { name := "keep_on_stop", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema410 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := .integer }
  · simp [schema410]
  · rfl
example (actual : List String) (h : RequiredPresent schema410 actual) : "draft_id" ∈ actual := by
  apply h { name := "draft_id", presence := .required, ty := .integer }
  · simp [schema410]
  · rfl
example (actual : List String) (h : RequiredPresent schema410 actual) : "rich_message" ∈ actual := by
  apply h { name := "rich_message", presence := .required, ty := (.reference "InputRichMessage") }
  · simp [schema410]
  · rfl

-- object RichMessageButton
def schema411 : List Field := [
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "style", presence := .optional, ty := .str },
  { name := "url", presence := .optional, ty := .str },
  { name := "callback_data", presence := .optional, ty := .str },
  { name := "web_app", presence := .optional, ty := (.reference "WebAppInfo") },
  { name := "login_url", presence := .optional, ty := (.reference "LoginUrl") },
  { name := "switch_inline_query", presence := .optional, ty := .str },
  { name := "switch_inline_query_current_chat", presence := .optional, ty := .str },
  { name := "switch_inline_query_chosen_chat", presence := .optional, ty := (.reference "SwitchInlineQueryChosenChat") },
  { name := "copy_text", presence := .optional, ty := (.reference "CopyTextButton") },
  { name := "disabled", presence := .optional, ty := (.reference "DisabledButton") }
]
example (actual : List String) (h : RequiredPresent schema411 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema411]
  · rfl

-- object RichTextBold
def schema412 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema412 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema412]
  · rfl
example (actual : List String) (h : RequiredPresent schema412 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema412]
  · rfl

-- object RichTextItalic
def schema413 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema413 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema413]
  · rfl
example (actual : List String) (h : RequiredPresent schema413 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema413]
  · rfl

-- object RichTextUnderline
def schema414 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema414 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema414]
  · rfl
example (actual : List String) (h : RequiredPresent schema414 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema414]
  · rfl

-- object RichTextStrikethrough
def schema415 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema415 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema415]
  · rfl
example (actual : List String) (h : RequiredPresent schema415 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema415]
  · rfl

-- object RichTextSpoiler
def schema416 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema416 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema416]
  · rfl
example (actual : List String) (h : RequiredPresent schema416 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema416]
  · rfl

-- object RichTextDateTime
def schema417 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "unix_time", presence := .required, ty := .integer },
  { name := "date_time_format", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema417 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema417]
  · rfl
example (actual : List String) (h : RequiredPresent schema417 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema417]
  · rfl
example (actual : List String) (h : RequiredPresent schema417 actual) : "unix_time" ∈ actual := by
  apply h { name := "unix_time", presence := .required, ty := .integer }
  · simp [schema417]
  · rfl
example (actual : List String) (h : RequiredPresent schema417 actual) : "date_time_format" ∈ actual := by
  apply h { name := "date_time_format", presence := .required, ty := .str }
  · simp [schema417]
  · rfl

-- object RichTextTextMention
def schema418 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "user", presence := .required, ty := (.reference "User") }
]
example (actual : List String) (h : RequiredPresent schema418 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema418]
  · rfl
example (actual : List String) (h : RequiredPresent schema418 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema418]
  · rfl
example (actual : List String) (h : RequiredPresent schema418 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema418]
  · rfl

-- object RichTextSubscript
def schema419 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema419 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema419]
  · rfl
example (actual : List String) (h : RequiredPresent schema419 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema419]
  · rfl

-- object RichTextSuperscript
def schema420 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema420 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema420]
  · rfl
example (actual : List String) (h : RequiredPresent schema420 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema420]
  · rfl

-- object RichTextMarked
def schema421 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema421 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema421]
  · rfl
example (actual : List String) (h : RequiredPresent schema421 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema421]
  · rfl

-- object RichTextCode
def schema422 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema422 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema422]
  · rfl
example (actual : List String) (h : RequiredPresent schema422 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema422]
  · rfl

-- object RichTextCustomEmoji
def schema423 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "custom_emoji_id", presence := .required, ty := .str },
  { name := "alternative_text", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema423 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema423]
  · rfl
example (actual : List String) (h : RequiredPresent schema423 actual) : "custom_emoji_id" ∈ actual := by
  apply h { name := "custom_emoji_id", presence := .required, ty := .str }
  · simp [schema423]
  · rfl
example (actual : List String) (h : RequiredPresent schema423 actual) : "alternative_text" ∈ actual := by
  apply h { name := "alternative_text", presence := .required, ty := .str }
  · simp [schema423]
  · rfl

-- object RichTextMathematicalExpression
def schema424 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "expression", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema424 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema424]
  · rfl
example (actual : List String) (h : RequiredPresent schema424 actual) : "expression" ∈ actual := by
  apply h { name := "expression", presence := .required, ty := .str }
  · simp [schema424]
  · rfl

-- object RichTextUrl
def schema425 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "url", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema425 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema425]
  · rfl
example (actual : List String) (h : RequiredPresent schema425 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema425]
  · rfl
example (actual : List String) (h : RequiredPresent schema425 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema425]
  · rfl

-- object RichTextEmailAddress
def schema426 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "email_address", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema426 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema426]
  · rfl
example (actual : List String) (h : RequiredPresent schema426 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema426]
  · rfl
example (actual : List String) (h : RequiredPresent schema426 actual) : "email_address" ∈ actual := by
  apply h { name := "email_address", presence := .required, ty := .str }
  · simp [schema426]
  · rfl

-- object RichTextPhoneNumber
def schema427 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "phone_number", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema427 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema427]
  · rfl
example (actual : List String) (h : RequiredPresent schema427 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema427]
  · rfl
example (actual : List String) (h : RequiredPresent schema427 actual) : "phone_number" ∈ actual := by
  apply h { name := "phone_number", presence := .required, ty := .str }
  · simp [schema427]
  · rfl

-- object RichTextBankCardNumber
def schema428 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "bank_card_number", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema428 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema428]
  · rfl
example (actual : List String) (h : RequiredPresent schema428 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema428]
  · rfl
example (actual : List String) (h : RequiredPresent schema428 actual) : "bank_card_number" ∈ actual := by
  apply h { name := "bank_card_number", presence := .required, ty := .str }
  · simp [schema428]
  · rfl

-- object RichTextTonAddress
def schema429 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "address", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema429 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema429]
  · rfl
example (actual : List String) (h : RequiredPresent schema429 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema429]
  · rfl
example (actual : List String) (h : RequiredPresent schema429 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema429]
  · rfl

-- object RichTextMention
def schema430 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "username", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema430 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema430]
  · rfl
example (actual : List String) (h : RequiredPresent schema430 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema430]
  · rfl
example (actual : List String) (h : RequiredPresent schema430 actual) : "username" ∈ actual := by
  apply h { name := "username", presence := .required, ty := .str }
  · simp [schema430]
  · rfl

-- object RichTextHashtag
def schema431 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "hashtag", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema431 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema431]
  · rfl
example (actual : List String) (h : RequiredPresent schema431 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema431]
  · rfl
example (actual : List String) (h : RequiredPresent schema431 actual) : "hashtag" ∈ actual := by
  apply h { name := "hashtag", presence := .required, ty := .str }
  · simp [schema431]
  · rfl

-- object RichTextCashtag
def schema432 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "cashtag", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema432 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema432]
  · rfl
example (actual : List String) (h : RequiredPresent schema432 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema432]
  · rfl
example (actual : List String) (h : RequiredPresent schema432 actual) : "cashtag" ∈ actual := by
  apply h { name := "cashtag", presence := .required, ty := .str }
  · simp [schema432]
  · rfl

-- object RichTextBotCommand
def schema433 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "bot_command", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema433 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema433]
  · rfl
example (actual : List String) (h : RequiredPresent schema433 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema433]
  · rfl
example (actual : List String) (h : RequiredPresent schema433 actual) : "bot_command" ∈ actual := by
  apply h { name := "bot_command", presence := .required, ty := .str }
  · simp [schema433]
  · rfl

-- object RichTextButton
def schema434 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "button", presence := .required, ty := (.reference "RichMessageButton") }
]
example (actual : List String) (h : RequiredPresent schema434 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema434]
  · rfl
example (actual : List String) (h : RequiredPresent schema434 actual) : "button" ∈ actual := by
  apply h { name := "button", presence := .required, ty := (.reference "RichMessageButton") }
  · simp [schema434]
  · rfl

-- object RichTextAnchor
def schema435 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema435 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema435]
  · rfl
example (actual : List String) (h : RequiredPresent schema435 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema435]
  · rfl

-- object RichTextAnchorLink
def schema436 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "anchor_name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema436 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema436]
  · rfl
example (actual : List String) (h : RequiredPresent schema436 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema436]
  · rfl
example (actual : List String) (h : RequiredPresent schema436 actual) : "anchor_name" ∈ actual := by
  apply h { name := "anchor_name", presence := .required, ty := .str }
  · simp [schema436]
  · rfl

-- object RichTextReference
def schema437 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema437 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema437]
  · rfl
example (actual : List String) (h : RequiredPresent schema437 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema437]
  · rfl
example (actual : List String) (h : RequiredPresent schema437 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema437]
  · rfl

-- object RichTextReferenceLink
def schema438 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "reference_name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema438 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema438]
  · rfl
example (actual : List String) (h : RequiredPresent schema438 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema438]
  · rfl
example (actual : List String) (h : RequiredPresent schema438 actual) : "reference_name" ∈ actual := by
  apply h { name := "reference_name", presence := .required, ty := .str }
  · simp [schema438]
  · rfl

-- object RichBlockCaption
def schema439 : List Field := [
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "credit", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema439 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema439]
  · rfl

-- object RichBlockTableCell
def schema440 : List Field := [
  { name := "text", presence := .optional, ty := (.reference "RichText") },
  { name := "is_header", presence := .optional, ty := .trueOnly },
  { name := "colspan", presence := .optional, ty := .integer },
  { name := "rowspan", presence := .optional, ty := .integer },
  { name := "align", presence := .required, ty := .str },
  { name := "valign", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema440 actual) : "align" ∈ actual := by
  apply h { name := "align", presence := .required, ty := .str }
  · simp [schema440]
  · rfl
example (actual : List String) (h : RequiredPresent schema440 actual) : "valign" ∈ actual := by
  apply h { name := "valign", presence := .required, ty := .str }
  · simp [schema440]
  · rfl

-- object RichBlockListItem
def schema441 : List Field := [
  { name := "label", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) },
  { name := "has_checkbox", presence := .optional, ty := .trueOnly },
  { name := "is_checked", presence := .optional, ty := .trueOnly },
  { name := "value", presence := .optional, ty := .integer },
  { name := "type", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema441 actual) : "label" ∈ actual := by
  apply h { name := "label", presence := .required, ty := .str }
  · simp [schema441]
  · rfl
example (actual : List String) (h : RequiredPresent schema441 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) }
  · simp [schema441]
  · rfl

-- object RichBlockParagraph
def schema442 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema442 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema442]
  · rfl
example (actual : List String) (h : RequiredPresent schema442 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema442]
  · rfl

-- object RichBlockSectionHeading
def schema443 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "size", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema443 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema443]
  · rfl
example (actual : List String) (h : RequiredPresent schema443 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema443]
  · rfl
example (actual : List String) (h : RequiredPresent schema443 actual) : "size" ∈ actual := by
  apply h { name := "size", presence := .required, ty := .integer }
  · simp [schema443]
  · rfl

-- object RichBlockPreformatted
def schema444 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "language", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema444 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema444]
  · rfl
example (actual : List String) (h : RequiredPresent schema444 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema444]
  · rfl

-- object RichBlockFooter
def schema445 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema445 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema445]
  · rfl
example (actual : List String) (h : RequiredPresent schema445 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema445]
  · rfl

-- object RichBlockDivider
def schema446 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema446 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema446]
  · rfl

-- object RichBlockMathematicalExpression
def schema447 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "expression", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema447 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema447]
  · rfl
example (actual : List String) (h : RequiredPresent schema447 actual) : "expression" ∈ actual := by
  apply h { name := "expression", presence := .required, ty := .str }
  · simp [schema447]
  · rfl

-- object RichBlockAnchor
def schema448 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema448 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema448]
  · rfl
example (actual : List String) (h : RequiredPresent schema448 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema448]
  · rfl

-- object RichBlockList
def schema449 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "items", presence := .required, ty := (.array (.reference "RichBlockListItem")) }
]
example (actual : List String) (h : RequiredPresent schema449 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema449]
  · rfl
example (actual : List String) (h : RequiredPresent schema449 actual) : "items" ∈ actual := by
  apply h { name := "items", presence := .required, ty := (.array (.reference "RichBlockListItem")) }
  · simp [schema449]
  · rfl

-- object RichBlockBlockQuotation
def schema450 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) },
  { name := "credit", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema450 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema450]
  · rfl
example (actual : List String) (h : RequiredPresent schema450 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) }
  · simp [schema450]
  · rfl

-- object RichBlockExpandableBlockQuotation
def schema451 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) },
  { name := "credit", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema451 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema451]
  · rfl
example (actual : List String) (h : RequiredPresent schema451 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) }
  · simp [schema451]
  · rfl

-- object RichBlockPullQuotation
def schema452 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "credit", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema452 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema452]
  · rfl
example (actual : List String) (h : RequiredPresent schema452 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema452]
  · rfl

-- object RichBlockCollage
def schema453 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema453 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema453]
  · rfl
example (actual : List String) (h : RequiredPresent schema453 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) }
  · simp [schema453]
  · rfl

-- object RichBlockSlideshow
def schema454 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema454 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema454]
  · rfl
example (actual : List String) (h : RequiredPresent schema454 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) }
  · simp [schema454]
  · rfl

-- object RichBlockTable
def schema455 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "cells", presence := .required, ty := (.array (.array (.reference "RichBlockTableCell"))) },
  { name := "is_bordered", presence := .optional, ty := .trueOnly },
  { name := "is_striped", presence := .optional, ty := .trueOnly },
  { name := "is_compact", presence := .optional, ty := .trueOnly },
  { name := "caption", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema455 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema455]
  · rfl
example (actual : List String) (h : RequiredPresent schema455 actual) : "cells" ∈ actual := by
  apply h { name := "cells", presence := .required, ty := (.array (.array (.reference "RichBlockTableCell"))) }
  · simp [schema455]
  · rfl

-- object RichBlockDetails
def schema456 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "summary", presence := .required, ty := (.reference "RichText") },
  { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) },
  { name := "is_open", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema456 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema456]
  · rfl
example (actual : List String) (h : RequiredPresent schema456 actual) : "summary" ∈ actual := by
  apply h { name := "summary", presence := .required, ty := (.reference "RichText") }
  · simp [schema456]
  · rfl
example (actual : List String) (h : RequiredPresent schema456 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "RichBlock")) }
  · simp [schema456]
  · rfl

-- object RichBlockMap
def schema457 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "location", presence := .required, ty := (.reference "Location") },
  { name := "zoom", presence := .required, ty := .integer },
  { name := "width", presence := .required, ty := .integer },
  { name := "height", presence := .required, ty := .integer },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema457 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema457]
  · rfl
example (actual : List String) (h : RequiredPresent schema457 actual) : "location" ∈ actual := by
  apply h { name := "location", presence := .required, ty := (.reference "Location") }
  · simp [schema457]
  · rfl
example (actual : List String) (h : RequiredPresent schema457 actual) : "zoom" ∈ actual := by
  apply h { name := "zoom", presence := .required, ty := .integer }
  · simp [schema457]
  · rfl
example (actual : List String) (h : RequiredPresent schema457 actual) : "width" ∈ actual := by
  apply h { name := "width", presence := .required, ty := .integer }
  · simp [schema457]
  · rfl
example (actual : List String) (h : RequiredPresent schema457 actual) : "height" ∈ actual := by
  apply h { name := "height", presence := .required, ty := .integer }
  · simp [schema457]
  · rfl

-- object RichBlockButtons
def schema458 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "buttons", presence := .required, ty := (.array (.reference "RichMessageButton")) },
  { name := "align", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema458 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema458]
  · rfl
example (actual : List String) (h : RequiredPresent schema458 actual) : "buttons" ∈ actual := by
  apply h { name := "buttons", presence := .required, ty := (.array (.reference "RichMessageButton")) }
  · simp [schema458]
  · rfl

-- object RichBlockAnimation
def schema459 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "animation", presence := .required, ty := (.reference "Animation") },
  { name := "has_spoiler", presence := .optional, ty := .trueOnly },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema459 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema459]
  · rfl
example (actual : List String) (h : RequiredPresent schema459 actual) : "animation" ∈ actual := by
  apply h { name := "animation", presence := .required, ty := (.reference "Animation") }
  · simp [schema459]
  · rfl

-- object RichBlockAudio
def schema460 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "audio", presence := .required, ty := (.reference "Audio") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema460 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema460]
  · rfl
example (actual : List String) (h : RequiredPresent schema460 actual) : "audio" ∈ actual := by
  apply h { name := "audio", presence := .required, ty := (.reference "Audio") }
  · simp [schema460]
  · rfl

-- object RichBlockDocument
def schema461 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "document", presence := .required, ty := (.reference "Document") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema461 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema461]
  · rfl
example (actual : List String) (h : RequiredPresent schema461 actual) : "document" ∈ actual := by
  apply h { name := "document", presence := .required, ty := (.reference "Document") }
  · simp [schema461]
  · rfl

-- object RichBlockPhoto
def schema462 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := (.array (.reference "PhotoSize")) },
  { name := "has_spoiler", presence := .optional, ty := .trueOnly },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema462 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema462]
  · rfl
example (actual : List String) (h : RequiredPresent schema462 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.array (.reference "PhotoSize")) }
  · simp [schema462]
  · rfl

-- object RichBlockVideo
def schema463 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "video", presence := .required, ty := (.reference "Video") },
  { name := "has_spoiler", presence := .optional, ty := .trueOnly },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema463 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema463]
  · rfl
example (actual : List String) (h : RequiredPresent schema463 actual) : "video" ∈ actual := by
  apply h { name := "video", presence := .required, ty := (.reference "Video") }
  · simp [schema463]
  · rfl

-- object RichBlockVoiceNote
def schema464 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "voice_note", presence := .required, ty := (.reference "Voice") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema464 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema464]
  · rfl
example (actual : List String) (h : RequiredPresent schema464 actual) : "voice_note" ∈ actual := by
  apply h { name := "voice_note", presence := .required, ty := (.reference "Voice") }
  · simp [schema464]
  · rfl

-- object RichBlockThinking
def schema465 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema465 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema465]
  · rfl
example (actual : List String) (h : RequiredPresent schema465 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema465]
  · rfl

-- object InputRichBlockListItem
def schema466 : List Field := [
  { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) },
  { name := "has_checkbox", presence := .optional, ty := .trueOnly },
  { name := "is_checked", presence := .optional, ty := .trueOnly },
  { name := "value", presence := .optional, ty := .integer },
  { name := "type", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema466 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) }
  · simp [schema466]
  · rfl

-- object InputRichBlockParagraph
def schema467 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema467 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema467]
  · rfl
example (actual : List String) (h : RequiredPresent schema467 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema467]
  · rfl

-- object InputRichBlockSectionHeading
def schema468 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "size", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema468 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema468]
  · rfl
example (actual : List String) (h : RequiredPresent schema468 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema468]
  · rfl
example (actual : List String) (h : RequiredPresent schema468 actual) : "size" ∈ actual := by
  apply h { name := "size", presence := .required, ty := .integer }
  · simp [schema468]
  · rfl

-- object InputRichBlockPreformatted
def schema469 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "language", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema469 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema469]
  · rfl
example (actual : List String) (h : RequiredPresent schema469 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema469]
  · rfl

-- object InputRichBlockFooter
def schema470 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema470 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema470]
  · rfl
example (actual : List String) (h : RequiredPresent schema470 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema470]
  · rfl

-- object InputRichBlockDivider
def schema471 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema471 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema471]
  · rfl

-- object InputRichBlockMathematicalExpression
def schema472 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "expression", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema472 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema472]
  · rfl
example (actual : List String) (h : RequiredPresent schema472 actual) : "expression" ∈ actual := by
  apply h { name := "expression", presence := .required, ty := .str }
  · simp [schema472]
  · rfl

-- object InputRichBlockAnchor
def schema473 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "name", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema473 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema473]
  · rfl
example (actual : List String) (h : RequiredPresent schema473 actual) : "name" ∈ actual := by
  apply h { name := "name", presence := .required, ty := .str }
  · simp [schema473]
  · rfl

-- object InputRichBlockList
def schema474 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "items", presence := .required, ty := (.array (.reference "InputRichBlockListItem")) }
]
example (actual : List String) (h : RequiredPresent schema474 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema474]
  · rfl
example (actual : List String) (h : RequiredPresent schema474 actual) : "items" ∈ actual := by
  apply h { name := "items", presence := .required, ty := (.array (.reference "InputRichBlockListItem")) }
  · simp [schema474]
  · rfl

-- object InputRichBlockBlockQuotation
def schema475 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) },
  { name := "credit", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema475 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema475]
  · rfl
example (actual : List String) (h : RequiredPresent schema475 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) }
  · simp [schema475]
  · rfl

-- object InputRichBlockExpandableBlockQuotation
def schema476 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) },
  { name := "credit", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema476 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema476]
  · rfl
example (actual : List String) (h : RequiredPresent schema476 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) }
  · simp [schema476]
  · rfl

-- object InputRichBlockPullQuotation
def schema477 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") },
  { name := "credit", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema477 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema477]
  · rfl
example (actual : List String) (h : RequiredPresent schema477 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema477]
  · rfl

-- object InputRichBlockCollage
def schema478 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema478 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema478]
  · rfl
example (actual : List String) (h : RequiredPresent schema478 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) }
  · simp [schema478]
  · rfl

-- object InputRichBlockSlideshow
def schema479 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema479 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema479]
  · rfl
example (actual : List String) (h : RequiredPresent schema479 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) }
  · simp [schema479]
  · rfl

-- object InputRichBlockTable
def schema480 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "cells", presence := .required, ty := (.array (.array (.reference "RichBlockTableCell"))) },
  { name := "is_bordered", presence := .optional, ty := .trueOnly },
  { name := "is_striped", presence := .optional, ty := .trueOnly },
  { name := "is_compact", presence := .optional, ty := .trueOnly },
  { name := "caption", presence := .optional, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema480 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema480]
  · rfl
example (actual : List String) (h : RequiredPresent schema480 actual) : "cells" ∈ actual := by
  apply h { name := "cells", presence := .required, ty := (.array (.array (.reference "RichBlockTableCell"))) }
  · simp [schema480]
  · rfl

-- object InputRichBlockDetails
def schema481 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "summary", presence := .required, ty := (.reference "RichText") },
  { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) },
  { name := "is_open", presence := .optional, ty := .trueOnly }
]
example (actual : List String) (h : RequiredPresent schema481 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema481]
  · rfl
example (actual : List String) (h : RequiredPresent schema481 actual) : "summary" ∈ actual := by
  apply h { name := "summary", presence := .required, ty := (.reference "RichText") }
  · simp [schema481]
  · rfl
example (actual : List String) (h : RequiredPresent schema481 actual) : "blocks" ∈ actual := by
  apply h { name := "blocks", presence := .required, ty := (.array (.reference "InputRichBlock")) }
  · simp [schema481]
  · rfl

-- object InputRichBlockMap
def schema482 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "location", presence := .required, ty := (.reference "Location") },
  { name := "zoom", presence := .optional, ty := .integer },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema482 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema482]
  · rfl
example (actual : List String) (h : RequiredPresent schema482 actual) : "location" ∈ actual := by
  apply h { name := "location", presence := .required, ty := (.reference "Location") }
  · simp [schema482]
  · rfl

-- object InputRichBlockButtons
def schema483 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "buttons", presence := .required, ty := (.array (.reference "RichMessageButton")) },
  { name := "align", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema483 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema483]
  · rfl
example (actual : List String) (h : RequiredPresent schema483 actual) : "buttons" ∈ actual := by
  apply h { name := "buttons", presence := .required, ty := (.array (.reference "RichMessageButton")) }
  · simp [schema483]
  · rfl

-- object InputRichBlockAnimation
def schema484 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "animation", presence := .required, ty := (.reference "InputMediaAnimation") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema484 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema484]
  · rfl
example (actual : List String) (h : RequiredPresent schema484 actual) : "animation" ∈ actual := by
  apply h { name := "animation", presence := .required, ty := (.reference "InputMediaAnimation") }
  · simp [schema484]
  · rfl

-- object InputRichBlockAudio
def schema485 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "audio", presence := .required, ty := (.reference "InputMediaAudio") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema485 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema485]
  · rfl
example (actual : List String) (h : RequiredPresent schema485 actual) : "audio" ∈ actual := by
  apply h { name := "audio", presence := .required, ty := (.reference "InputMediaAudio") }
  · simp [schema485]
  · rfl

-- object InputRichBlockDocument
def schema486 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "document", presence := .required, ty := (.reference "InputMediaDocument") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema486 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema486]
  · rfl
example (actual : List String) (h : RequiredPresent schema486 actual) : "document" ∈ actual := by
  apply h { name := "document", presence := .required, ty := (.reference "InputMediaDocument") }
  · simp [schema486]
  · rfl

-- object InputRichBlockPhoto
def schema487 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := (.reference "InputMediaPhoto") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema487 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema487]
  · rfl
example (actual : List String) (h : RequiredPresent schema487 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.reference "InputMediaPhoto") }
  · simp [schema487]
  · rfl

-- object InputRichBlockVideo
def schema488 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "video", presence := .required, ty := (.reference "InputMediaVideo") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema488 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema488]
  · rfl
example (actual : List String) (h : RequiredPresent schema488 actual) : "video" ∈ actual := by
  apply h { name := "video", presence := .required, ty := (.reference "InputMediaVideo") }
  · simp [schema488]
  · rfl

-- object InputRichBlockVoiceNote
def schema489 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "voice_note", presence := .required, ty := (.reference "InputMediaVoiceNote") },
  { name := "caption", presence := .optional, ty := (.reference "RichBlockCaption") }
]
example (actual : List String) (h : RequiredPresent schema489 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema489]
  · rfl
example (actual : List String) (h : RequiredPresent schema489 actual) : "voice_note" ∈ actual := by
  apply h { name := "voice_note", presence := .required, ty := (.reference "InputMediaVoiceNote") }
  · simp [schema489]
  · rfl

-- object InputRichBlockThinking
def schema490 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "text", presence := .required, ty := (.reference "RichText") }
]
example (actual : List String) (h : RequiredPresent schema490 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema490]
  · rfl
example (actual : List String) (h : RequiredPresent schema490 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := (.reference "RichText") }
  · simp [schema490]
  · rfl

-- object InlineQuery
def schema491 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "query", presence := .required, ty := .str },
  { name := "offset", presence := .required, ty := .str },
  { name := "chat_type", presence := .optional, ty := .str },
  { name := "location", presence := .optional, ty := (.reference "Location") }
]
example (actual : List String) (h : RequiredPresent schema491 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema491]
  · rfl
example (actual : List String) (h : RequiredPresent schema491 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema491]
  · rfl
example (actual : List String) (h : RequiredPresent schema491 actual) : "query" ∈ actual := by
  apply h { name := "query", presence := .required, ty := .str }
  · simp [schema491]
  · rfl
example (actual : List String) (h : RequiredPresent schema491 actual) : "offset" ∈ actual := by
  apply h { name := "offset", presence := .required, ty := .str }
  · simp [schema491]
  · rfl

-- method answerInlineQuery
def schema492 : List Field := [
  { name := "inline_query_id", presence := .required, ty := .str },
  { name := "results", presence := .required, ty := (.array (.reference "InlineQueryResult")) },
  { name := "cache_time", presence := .optional, ty := .integer },
  { name := "is_personal", presence := .optional, ty := .bool },
  { name := "next_offset", presence := .optional, ty := .str },
  { name := "button", presence := .optional, ty := (.reference "InlineQueryResultsButton") }
]
example (actual : List String) (h : RequiredPresent schema492 actual) : "inline_query_id" ∈ actual := by
  apply h { name := "inline_query_id", presence := .required, ty := .str }
  · simp [schema492]
  · rfl
example (actual : List String) (h : RequiredPresent schema492 actual) : "results" ∈ actual := by
  apply h { name := "results", presence := .required, ty := (.array (.reference "InlineQueryResult")) }
  · simp [schema492]
  · rfl

-- object InlineQueryResultsButton
def schema493 : List Field := [
  { name := "text", presence := .required, ty := .str },
  { name := "web_app", presence := .optional, ty := (.reference "WebAppInfo") },
  { name := "start_parameter", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema493 actual) : "text" ∈ actual := by
  apply h { name := "text", presence := .required, ty := .str }
  · simp [schema493]
  · rfl

-- object InlineQueryResultArticle
def schema494 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "input_message_content", presence := .required, ty := (.reference "InputMessageContent") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "url", presence := .optional, ty := .str },
  { name := "description", presence := .optional, ty := .str },
  { name := "thumbnail_url", presence := .optional, ty := .str },
  { name := "thumbnail_width", presence := .optional, ty := .integer },
  { name := "thumbnail_height", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema494 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema494]
  · rfl
example (actual : List String) (h : RequiredPresent schema494 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema494]
  · rfl
example (actual : List String) (h : RequiredPresent schema494 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema494]
  · rfl
example (actual : List String) (h : RequiredPresent schema494 actual) : "input_message_content" ∈ actual := by
  apply h { name := "input_message_content", presence := .required, ty := (.reference "InputMessageContent") }
  · simp [schema494]
  · rfl

-- object InlineQueryResultPhoto
def schema495 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "photo_url", presence := .required, ty := .str },
  { name := "thumbnail_url", presence := .required, ty := .str },
  { name := "photo_width", presence := .optional, ty := .integer },
  { name := "photo_height", presence := .optional, ty := .integer },
  { name := "title", presence := .optional, ty := .str },
  { name := "description", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema495 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema495]
  · rfl
example (actual : List String) (h : RequiredPresent schema495 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema495]
  · rfl
example (actual : List String) (h : RequiredPresent schema495 actual) : "photo_url" ∈ actual := by
  apply h { name := "photo_url", presence := .required, ty := .str }
  · simp [schema495]
  · rfl
example (actual : List String) (h : RequiredPresent schema495 actual) : "thumbnail_url" ∈ actual := by
  apply h { name := "thumbnail_url", presence := .required, ty := .str }
  · simp [schema495]
  · rfl

-- object InlineQueryResultGif
def schema496 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "gif_url", presence := .required, ty := .str },
  { name := "gif_width", presence := .optional, ty := .integer },
  { name := "gif_height", presence := .optional, ty := .integer },
  { name := "gif_duration", presence := .optional, ty := .integer },
  { name := "thumbnail_url", presence := .required, ty := .str },
  { name := "thumbnail_mime_type", presence := .optional, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema496 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema496]
  · rfl
example (actual : List String) (h : RequiredPresent schema496 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema496]
  · rfl
example (actual : List String) (h : RequiredPresent schema496 actual) : "gif_url" ∈ actual := by
  apply h { name := "gif_url", presence := .required, ty := .str }
  · simp [schema496]
  · rfl
example (actual : List String) (h : RequiredPresent schema496 actual) : "thumbnail_url" ∈ actual := by
  apply h { name := "thumbnail_url", presence := .required, ty := .str }
  · simp [schema496]
  · rfl

-- object InlineQueryResultMpeg4Gif
def schema497 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "mpeg4_url", presence := .required, ty := .str },
  { name := "mpeg4_width", presence := .optional, ty := .integer },
  { name := "mpeg4_height", presence := .optional, ty := .integer },
  { name := "mpeg4_duration", presence := .optional, ty := .integer },
  { name := "thumbnail_url", presence := .required, ty := .str },
  { name := "thumbnail_mime_type", presence := .optional, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema497 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema497]
  · rfl
example (actual : List String) (h : RequiredPresent schema497 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema497]
  · rfl
example (actual : List String) (h : RequiredPresent schema497 actual) : "mpeg4_url" ∈ actual := by
  apply h { name := "mpeg4_url", presence := .required, ty := .str }
  · simp [schema497]
  · rfl
example (actual : List String) (h : RequiredPresent schema497 actual) : "thumbnail_url" ∈ actual := by
  apply h { name := "thumbnail_url", presence := .required, ty := .str }
  · simp [schema497]
  · rfl

-- object InlineQueryResultVideo
def schema498 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "video_url", presence := .required, ty := .str },
  { name := "mime_type", presence := .required, ty := .str },
  { name := "thumbnail_url", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "video_width", presence := .optional, ty := .integer },
  { name := "video_height", presence := .optional, ty := .integer },
  { name := "video_duration", presence := .optional, ty := .integer },
  { name := "description", presence := .optional, ty := .str },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema498 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema498]
  · rfl
example (actual : List String) (h : RequiredPresent schema498 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema498]
  · rfl
example (actual : List String) (h : RequiredPresent schema498 actual) : "video_url" ∈ actual := by
  apply h { name := "video_url", presence := .required, ty := .str }
  · simp [schema498]
  · rfl
example (actual : List String) (h : RequiredPresent schema498 actual) : "mime_type" ∈ actual := by
  apply h { name := "mime_type", presence := .required, ty := .str }
  · simp [schema498]
  · rfl
example (actual : List String) (h : RequiredPresent schema498 actual) : "thumbnail_url" ∈ actual := by
  apply h { name := "thumbnail_url", presence := .required, ty := .str }
  · simp [schema498]
  · rfl
example (actual : List String) (h : RequiredPresent schema498 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema498]
  · rfl

-- object InlineQueryResultAudio
def schema499 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "audio_url", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "performer", presence := .optional, ty := .str },
  { name := "audio_duration", presence := .optional, ty := .integer },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema499 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema499]
  · rfl
example (actual : List String) (h : RequiredPresent schema499 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema499]
  · rfl
example (actual : List String) (h : RequiredPresent schema499 actual) : "audio_url" ∈ actual := by
  apply h { name := "audio_url", presence := .required, ty := .str }
  · simp [schema499]
  · rfl
example (actual : List String) (h : RequiredPresent schema499 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema499]
  · rfl

-- object InlineQueryResultVoice
def schema500 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "voice_url", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "voice_duration", presence := .optional, ty := .integer },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema500 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema500]
  · rfl
example (actual : List String) (h : RequiredPresent schema500 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema500]
  · rfl
example (actual : List String) (h : RequiredPresent schema500 actual) : "voice_url" ∈ actual := by
  apply h { name := "voice_url", presence := .required, ty := .str }
  · simp [schema500]
  · rfl
example (actual : List String) (h : RequiredPresent schema500 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema500]
  · rfl

-- object InlineQueryResultDocument
def schema501 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "document_url", presence := .required, ty := .str },
  { name := "mime_type", presence := .required, ty := .str },
  { name := "description", presence := .optional, ty := .str },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") },
  { name := "thumbnail_url", presence := .optional, ty := .str },
  { name := "thumbnail_width", presence := .optional, ty := .integer },
  { name := "thumbnail_height", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema501 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema501]
  · rfl
example (actual : List String) (h : RequiredPresent schema501 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema501]
  · rfl
example (actual : List String) (h : RequiredPresent schema501 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema501]
  · rfl
example (actual : List String) (h : RequiredPresent schema501 actual) : "document_url" ∈ actual := by
  apply h { name := "document_url", presence := .required, ty := .str }
  · simp [schema501]
  · rfl
example (actual : List String) (h : RequiredPresent schema501 actual) : "mime_type" ∈ actual := by
  apply h { name := "mime_type", presence := .required, ty := .str }
  · simp [schema501]
  · rfl

-- object InlineQueryResultLocation
def schema502 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "title", presence := .required, ty := .str },
  { name := "horizontal_accuracy", presence := .optional, ty := .number },
  { name := "live_period", presence := .optional, ty := .integer },
  { name := "heading", presence := .optional, ty := .integer },
  { name := "proximity_alert_radius", presence := .optional, ty := .integer },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") },
  { name := "thumbnail_url", presence := .optional, ty := .str },
  { name := "thumbnail_width", presence := .optional, ty := .integer },
  { name := "thumbnail_height", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema502 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema502]
  · rfl
example (actual : List String) (h : RequiredPresent schema502 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema502]
  · rfl
example (actual : List String) (h : RequiredPresent schema502 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema502]
  · rfl
example (actual : List String) (h : RequiredPresent schema502 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema502]
  · rfl
example (actual : List String) (h : RequiredPresent schema502 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema502]
  · rfl

-- object InlineQueryResultVenue
def schema503 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "title", presence := .required, ty := .str },
  { name := "address", presence := .required, ty := .str },
  { name := "foursquare_id", presence := .optional, ty := .str },
  { name := "foursquare_type", presence := .optional, ty := .str },
  { name := "google_place_id", presence := .optional, ty := .str },
  { name := "google_place_type", presence := .optional, ty := .str },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") },
  { name := "thumbnail_url", presence := .optional, ty := .str },
  { name := "thumbnail_width", presence := .optional, ty := .integer },
  { name := "thumbnail_height", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema503 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema503]
  · rfl
example (actual : List String) (h : RequiredPresent schema503 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema503]
  · rfl
example (actual : List String) (h : RequiredPresent schema503 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema503]
  · rfl
example (actual : List String) (h : RequiredPresent schema503 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema503]
  · rfl
example (actual : List String) (h : RequiredPresent schema503 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema503]
  · rfl
example (actual : List String) (h : RequiredPresent schema503 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema503]
  · rfl

-- object InlineQueryResultContact
def schema504 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "phone_number", presence := .required, ty := .str },
  { name := "first_name", presence := .required, ty := .str },
  { name := "last_name", presence := .optional, ty := .str },
  { name := "vcard", presence := .optional, ty := .str },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") },
  { name := "thumbnail_url", presence := .optional, ty := .str },
  { name := "thumbnail_width", presence := .optional, ty := .integer },
  { name := "thumbnail_height", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema504 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema504]
  · rfl
example (actual : List String) (h : RequiredPresent schema504 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema504]
  · rfl
example (actual : List String) (h : RequiredPresent schema504 actual) : "phone_number" ∈ actual := by
  apply h { name := "phone_number", presence := .required, ty := .str }
  · simp [schema504]
  · rfl
example (actual : List String) (h : RequiredPresent schema504 actual) : "first_name" ∈ actual := by
  apply h { name := "first_name", presence := .required, ty := .str }
  · simp [schema504]
  · rfl

-- object InlineQueryResultGame
def schema505 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "game_short_name", presence := .required, ty := .str },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema505 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema505]
  · rfl
example (actual : List String) (h : RequiredPresent schema505 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema505]
  · rfl
example (actual : List String) (h : RequiredPresent schema505 actual) : "game_short_name" ∈ actual := by
  apply h { name := "game_short_name", presence := .required, ty := .str }
  · simp [schema505]
  · rfl

-- object InlineQueryResultCachedPhoto
def schema506 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "photo_file_id", presence := .required, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "description", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema506 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema506]
  · rfl
example (actual : List String) (h : RequiredPresent schema506 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema506]
  · rfl
example (actual : List String) (h : RequiredPresent schema506 actual) : "photo_file_id" ∈ actual := by
  apply h { name := "photo_file_id", presence := .required, ty := .str }
  · simp [schema506]
  · rfl

-- object InlineQueryResultCachedGif
def schema507 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "gif_file_id", presence := .required, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema507 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema507]
  · rfl
example (actual : List String) (h : RequiredPresent schema507 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema507]
  · rfl
example (actual : List String) (h : RequiredPresent schema507 actual) : "gif_file_id" ∈ actual := by
  apply h { name := "gif_file_id", presence := .required, ty := .str }
  · simp [schema507]
  · rfl

-- object InlineQueryResultCachedMpeg4Gif
def schema508 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "mpeg4_file_id", presence := .required, ty := .str },
  { name := "title", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema508 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema508]
  · rfl
example (actual : List String) (h : RequiredPresent schema508 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema508]
  · rfl
example (actual : List String) (h : RequiredPresent schema508 actual) : "mpeg4_file_id" ∈ actual := by
  apply h { name := "mpeg4_file_id", presence := .required, ty := .str }
  · simp [schema508]
  · rfl

-- object InlineQueryResultCachedSticker
def schema509 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "sticker_file_id", presence := .required, ty := .str },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema509 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema509]
  · rfl
example (actual : List String) (h : RequiredPresent schema509 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema509]
  · rfl
example (actual : List String) (h : RequiredPresent schema509 actual) : "sticker_file_id" ∈ actual := by
  apply h { name := "sticker_file_id", presence := .required, ty := .str }
  · simp [schema509]
  · rfl

-- object InlineQueryResultCachedDocument
def schema510 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "document_file_id", presence := .required, ty := .str },
  { name := "description", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema510 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema510]
  · rfl
example (actual : List String) (h : RequiredPresent schema510 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema510]
  · rfl
example (actual : List String) (h : RequiredPresent schema510 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema510]
  · rfl
example (actual : List String) (h : RequiredPresent schema510 actual) : "document_file_id" ∈ actual := by
  apply h { name := "document_file_id", presence := .required, ty := .str }
  · simp [schema510]
  · rfl

-- object InlineQueryResultCachedVideo
def schema511 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "video_file_id", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "description", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema511 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema511]
  · rfl
example (actual : List String) (h : RequiredPresent schema511 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema511]
  · rfl
example (actual : List String) (h : RequiredPresent schema511 actual) : "video_file_id" ∈ actual := by
  apply h { name := "video_file_id", presence := .required, ty := .str }
  · simp [schema511]
  · rfl
example (actual : List String) (h : RequiredPresent schema511 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema511]
  · rfl

-- object InlineQueryResultCachedVoice
def schema512 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "voice_file_id", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema512 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema512]
  · rfl
example (actual : List String) (h : RequiredPresent schema512 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema512]
  · rfl
example (actual : List String) (h : RequiredPresent schema512 actual) : "voice_file_id" ∈ actual := by
  apply h { name := "voice_file_id", presence := .required, ty := .str }
  · simp [schema512]
  · rfl
example (actual : List String) (h : RequiredPresent schema512 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema512]
  · rfl

-- object InlineQueryResultCachedAudio
def schema513 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "id", presence := .required, ty := .str },
  { name := "audio_file_id", presence := .required, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") },
  { name := "input_message_content", presence := .optional, ty := (.reference "InputMessageContent") }
]
example (actual : List String) (h : RequiredPresent schema513 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema513]
  · rfl
example (actual : List String) (h : RequiredPresent schema513 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema513]
  · rfl
example (actual : List String) (h : RequiredPresent schema513 actual) : "audio_file_id" ∈ actual := by
  apply h { name := "audio_file_id", presence := .required, ty := .str }
  · simp [schema513]
  · rfl

-- object InputTextMessageContent
def schema514 : List Field := [
  { name := "message_text", presence := .required, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "link_preview_options", presence := .optional, ty := (.reference "LinkPreviewOptions") }
]
example (actual : List String) (h : RequiredPresent schema514 actual) : "message_text" ∈ actual := by
  apply h { name := "message_text", presence := .required, ty := .str }
  · simp [schema514]
  · rfl

-- object InputRichMessageContent
def schema515 : List Field := [
  { name := "rich_message", presence := .required, ty := (.reference "InputRichMessage") }
]
example (actual : List String) (h : RequiredPresent schema515 actual) : "rich_message" ∈ actual := by
  apply h { name := "rich_message", presence := .required, ty := (.reference "InputRichMessage") }
  · simp [schema515]
  · rfl

-- object InputLocationMessageContent
def schema516 : List Field := [
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "horizontal_accuracy", presence := .optional, ty := .number },
  { name := "live_period", presence := .optional, ty := .integer },
  { name := "heading", presence := .optional, ty := .integer },
  { name := "proximity_alert_radius", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema516 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema516]
  · rfl
example (actual : List String) (h : RequiredPresent schema516 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema516]
  · rfl

-- object InputVenueMessageContent
def schema517 : List Field := [
  { name := "latitude", presence := .required, ty := .number },
  { name := "longitude", presence := .required, ty := .number },
  { name := "title", presence := .required, ty := .str },
  { name := "address", presence := .required, ty := .str },
  { name := "foursquare_id", presence := .optional, ty := .str },
  { name := "foursquare_type", presence := .optional, ty := .str },
  { name := "google_place_id", presence := .optional, ty := .str },
  { name := "google_place_type", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema517 actual) : "latitude" ∈ actual := by
  apply h { name := "latitude", presence := .required, ty := .number }
  · simp [schema517]
  · rfl
example (actual : List String) (h : RequiredPresent schema517 actual) : "longitude" ∈ actual := by
  apply h { name := "longitude", presence := .required, ty := .number }
  · simp [schema517]
  · rfl
example (actual : List String) (h : RequiredPresent schema517 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema517]
  · rfl
example (actual : List String) (h : RequiredPresent schema517 actual) : "address" ∈ actual := by
  apply h { name := "address", presence := .required, ty := .str }
  · simp [schema517]
  · rfl

-- object InputContactMessageContent
def schema518 : List Field := [
  { name := "phone_number", presence := .required, ty := .str },
  { name := "first_name", presence := .required, ty := .str },
  { name := "last_name", presence := .optional, ty := .str },
  { name := "vcard", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema518 actual) : "phone_number" ∈ actual := by
  apply h { name := "phone_number", presence := .required, ty := .str }
  · simp [schema518]
  · rfl
example (actual : List String) (h : RequiredPresent schema518 actual) : "first_name" ∈ actual := by
  apply h { name := "first_name", presence := .required, ty := .str }
  · simp [schema518]
  · rfl

-- object InputInvoiceMessageContent
def schema519 : List Field := [
  { name := "title", presence := .required, ty := .str },
  { name := "description", presence := .required, ty := .str },
  { name := "payload", presence := .required, ty := .str },
  { name := "provider_token", presence := .optional, ty := .str },
  { name := "currency", presence := .required, ty := .str },
  { name := "prices", presence := .required, ty := (.array (.reference "LabeledPrice")) },
  { name := "max_tip_amount", presence := .optional, ty := .integer },
  { name := "suggested_tip_amounts", presence := .optional, ty := (.array .integer) },
  { name := "provider_data", presence := .optional, ty := .str },
  { name := "photo_url", presence := .optional, ty := .str },
  { name := "photo_size", presence := .optional, ty := .integer },
  { name := "photo_width", presence := .optional, ty := .integer },
  { name := "photo_height", presence := .optional, ty := .integer },
  { name := "need_name", presence := .optional, ty := .bool },
  { name := "need_phone_number", presence := .optional, ty := .bool },
  { name := "need_email", presence := .optional, ty := .bool },
  { name := "need_shipping_address", presence := .optional, ty := .bool },
  { name := "send_phone_number_to_provider", presence := .optional, ty := .bool },
  { name := "send_email_to_provider", presence := .optional, ty := .bool },
  { name := "is_flexible", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema519 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema519]
  · rfl
example (actual : List String) (h : RequiredPresent schema519 actual) : "description" ∈ actual := by
  apply h { name := "description", presence := .required, ty := .str }
  · simp [schema519]
  · rfl
example (actual : List String) (h : RequiredPresent schema519 actual) : "payload" ∈ actual := by
  apply h { name := "payload", presence := .required, ty := .str }
  · simp [schema519]
  · rfl
example (actual : List String) (h : RequiredPresent schema519 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema519]
  · rfl
example (actual : List String) (h : RequiredPresent schema519 actual) : "prices" ∈ actual := by
  apply h { name := "prices", presence := .required, ty := (.array (.reference "LabeledPrice")) }
  · simp [schema519]
  · rfl

-- object InputWidgetMessageContent
def schema520 : List Field := [
  { name := "html", presence := .required, ty := .str },
  { name := "width", presence := .optional, ty := .integer },
  { name := "height", presence := .optional, ty := .integer },
  { name := "public_data", presence := .optional, ty := .str },
  { name := "chat_data", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool },
  { name := "allow_queries", presence := .optional, ty := .bool },
  { name := "is_shared", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema520 actual) : "html" ∈ actual := by
  apply h { name := "html", presence := .required, ty := .str }
  · simp [schema520]
  · rfl

-- object InputSharedWidgetMessageContent
def schema521 : List Field := [
  { name := "widget_id", presence := .required, ty := .str },
  { name := "chat_data", presence := .optional, ty := .str },
  { name := "caption", presence := .optional, ty := .str },
  { name := "parse_mode", presence := .optional, ty := .str },
  { name := "caption_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "show_caption_above_media", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema521 actual) : "widget_id" ∈ actual := by
  apply h { name := "widget_id", presence := .required, ty := .str }
  · simp [schema521]
  · rfl

-- object ChosenInlineResult
def schema522 : List Field := [
  { name := "result_id", presence := .required, ty := .str },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "location", presence := .optional, ty := (.reference "Location") },
  { name := "inline_message_id", presence := .optional, ty := .str },
  { name := "query", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema522 actual) : "result_id" ∈ actual := by
  apply h { name := "result_id", presence := .required, ty := .str }
  · simp [schema522]
  · rfl
example (actual : List String) (h : RequiredPresent schema522 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema522]
  · rfl
example (actual : List String) (h : RequiredPresent schema522 actual) : "query" ∈ actual := by
  apply h { name := "query", presence := .required, ty := .str }
  · simp [schema522]
  · rfl

-- method sendInvoice
def schema523 : List Field := [
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "direct_messages_topic_id", presence := .optional, ty := .integer },
  { name := "title", presence := .required, ty := .str },
  { name := "description", presence := .required, ty := .str },
  { name := "payload", presence := .required, ty := .str },
  { name := "provider_token", presence := .optional, ty := .str },
  { name := "currency", presence := .required, ty := .str },
  { name := "prices", presence := .required, ty := (.array (.reference "LabeledPrice")) },
  { name := "max_tip_amount", presence := .optional, ty := .integer },
  { name := "suggested_tip_amounts", presence := .optional, ty := (.array .integer) },
  { name := "start_parameter", presence := .optional, ty := .str },
  { name := "provider_data", presence := .optional, ty := .str },
  { name := "photo_url", presence := .optional, ty := .str },
  { name := "photo_size", presence := .optional, ty := .integer },
  { name := "photo_width", presence := .optional, ty := .integer },
  { name := "photo_height", presence := .optional, ty := .integer },
  { name := "need_name", presence := .optional, ty := .bool },
  { name := "need_phone_number", presence := .optional, ty := .bool },
  { name := "need_email", presence := .optional, ty := .bool },
  { name := "need_shipping_address", presence := .optional, ty := .bool },
  { name := "send_phone_number_to_provider", presence := .optional, ty := .bool },
  { name := "send_email_to_provider", presence := .optional, ty := .bool },
  { name := "is_flexible", presence := .optional, ty := .bool },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "suggested_post_parameters", presence := .optional, ty := (.reference "SuggestedPostParameters") },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema523 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema523]
  · rfl
example (actual : List String) (h : RequiredPresent schema523 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema523]
  · rfl
example (actual : List String) (h : RequiredPresent schema523 actual) : "description" ∈ actual := by
  apply h { name := "description", presence := .required, ty := .str }
  · simp [schema523]
  · rfl
example (actual : List String) (h : RequiredPresent schema523 actual) : "payload" ∈ actual := by
  apply h { name := "payload", presence := .required, ty := .str }
  · simp [schema523]
  · rfl
example (actual : List String) (h : RequiredPresent schema523 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema523]
  · rfl
example (actual : List String) (h : RequiredPresent schema523 actual) : "prices" ∈ actual := by
  apply h { name := "prices", presence := .required, ty := (.array (.reference "LabeledPrice")) }
  · simp [schema523]
  · rfl

-- method createInvoiceLink
def schema524 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "description", presence := .required, ty := .str },
  { name := "payload", presence := .required, ty := .str },
  { name := "provider_token", presence := .optional, ty := .str },
  { name := "currency", presence := .required, ty := .str },
  { name := "prices", presence := .required, ty := (.array (.reference "LabeledPrice")) },
  { name := "subscription_period", presence := .optional, ty := .integer },
  { name := "max_tip_amount", presence := .optional, ty := .integer },
  { name := "suggested_tip_amounts", presence := .optional, ty := (.array .integer) },
  { name := "provider_data", presence := .optional, ty := .str },
  { name := "photo_url", presence := .optional, ty := .str },
  { name := "photo_size", presence := .optional, ty := .integer },
  { name := "photo_width", presence := .optional, ty := .integer },
  { name := "photo_height", presence := .optional, ty := .integer },
  { name := "need_name", presence := .optional, ty := .bool },
  { name := "need_phone_number", presence := .optional, ty := .bool },
  { name := "need_email", presence := .optional, ty := .bool },
  { name := "need_shipping_address", presence := .optional, ty := .bool },
  { name := "send_phone_number_to_provider", presence := .optional, ty := .bool },
  { name := "send_email_to_provider", presence := .optional, ty := .bool },
  { name := "is_flexible", presence := .optional, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema524 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema524]
  · rfl
example (actual : List String) (h : RequiredPresent schema524 actual) : "description" ∈ actual := by
  apply h { name := "description", presence := .required, ty := .str }
  · simp [schema524]
  · rfl
example (actual : List String) (h : RequiredPresent schema524 actual) : "payload" ∈ actual := by
  apply h { name := "payload", presence := .required, ty := .str }
  · simp [schema524]
  · rfl
example (actual : List String) (h : RequiredPresent schema524 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema524]
  · rfl
example (actual : List String) (h : RequiredPresent schema524 actual) : "prices" ∈ actual := by
  apply h { name := "prices", presence := .required, ty := (.array (.reference "LabeledPrice")) }
  · simp [schema524]
  · rfl

-- method answerShippingQuery
def schema525 : List Field := [
  { name := "shipping_query_id", presence := .required, ty := .str },
  { name := "ok", presence := .required, ty := .bool },
  { name := "shipping_options", presence := .optional, ty := (.array (.reference "ShippingOption")) },
  { name := "error_message", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema525 actual) : "shipping_query_id" ∈ actual := by
  apply h { name := "shipping_query_id", presence := .required, ty := .str }
  · simp [schema525]
  · rfl
example (actual : List String) (h : RequiredPresent schema525 actual) : "ok" ∈ actual := by
  apply h { name := "ok", presence := .required, ty := .bool }
  · simp [schema525]
  · rfl

-- method answerPreCheckoutQuery
def schema526 : List Field := [
  { name := "pre_checkout_query_id", presence := .required, ty := .str },
  { name := "ok", presence := .required, ty := .bool },
  { name := "error_message", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema526 actual) : "pre_checkout_query_id" ∈ actual := by
  apply h { name := "pre_checkout_query_id", presence := .required, ty := .str }
  · simp [schema526]
  · rfl
example (actual : List String) (h : RequiredPresent schema526 actual) : "ok" ∈ actual := by
  apply h { name := "ok", presence := .required, ty := .bool }
  · simp [schema526]
  · rfl

-- method getStarTransactions
def schema527 : List Field := [
  { name := "offset", presence := .optional, ty := .integer },
  { name := "limit", presence := .optional, ty := .integer }
]

-- method refundStarPayment
def schema528 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "telegram_payment_charge_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema528 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema528]
  · rfl
example (actual : List String) (h : RequiredPresent schema528 actual) : "telegram_payment_charge_id" ∈ actual := by
  apply h { name := "telegram_payment_charge_id", presence := .required, ty := .str }
  · simp [schema528]
  · rfl

-- method editUserStarSubscription
def schema529 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "telegram_payment_charge_id", presence := .required, ty := .str },
  { name := "is_canceled", presence := .required, ty := .bool }
]
example (actual : List String) (h : RequiredPresent schema529 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema529]
  · rfl
example (actual : List String) (h : RequiredPresent schema529 actual) : "telegram_payment_charge_id" ∈ actual := by
  apply h { name := "telegram_payment_charge_id", presence := .required, ty := .str }
  · simp [schema529]
  · rfl
example (actual : List String) (h : RequiredPresent schema529 actual) : "is_canceled" ∈ actual := by
  apply h { name := "is_canceled", presence := .required, ty := .bool }
  · simp [schema529]
  · rfl

-- object LabeledPrice
def schema530 : List Field := [
  { name := "label", presence := .required, ty := .str },
  { name := "amount", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema530 actual) : "label" ∈ actual := by
  apply h { name := "label", presence := .required, ty := .str }
  · simp [schema530]
  · rfl
example (actual : List String) (h : RequiredPresent schema530 actual) : "amount" ∈ actual := by
  apply h { name := "amount", presence := .required, ty := .integer }
  · simp [schema530]
  · rfl

-- object Invoice
def schema531 : List Field := [
  { name := "title", presence := .required, ty := .str },
  { name := "description", presence := .required, ty := .str },
  { name := "start_parameter", presence := .required, ty := .str },
  { name := "currency", presence := .required, ty := .str },
  { name := "total_amount", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema531 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema531]
  · rfl
example (actual : List String) (h : RequiredPresent schema531 actual) : "description" ∈ actual := by
  apply h { name := "description", presence := .required, ty := .str }
  · simp [schema531]
  · rfl
example (actual : List String) (h : RequiredPresent schema531 actual) : "start_parameter" ∈ actual := by
  apply h { name := "start_parameter", presence := .required, ty := .str }
  · simp [schema531]
  · rfl
example (actual : List String) (h : RequiredPresent schema531 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema531]
  · rfl
example (actual : List String) (h : RequiredPresent schema531 actual) : "total_amount" ∈ actual := by
  apply h { name := "total_amount", presence := .required, ty := .integer }
  · simp [schema531]
  · rfl

-- object ShippingAddress
def schema532 : List Field := [
  { name := "country_code", presence := .required, ty := .str },
  { name := "state", presence := .required, ty := .str },
  { name := "city", presence := .required, ty := .str },
  { name := "street_line1", presence := .required, ty := .str },
  { name := "street_line2", presence := .required, ty := .str },
  { name := "post_code", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema532 actual) : "country_code" ∈ actual := by
  apply h { name := "country_code", presence := .required, ty := .str }
  · simp [schema532]
  · rfl
example (actual : List String) (h : RequiredPresent schema532 actual) : "state" ∈ actual := by
  apply h { name := "state", presence := .required, ty := .str }
  · simp [schema532]
  · rfl
example (actual : List String) (h : RequiredPresent schema532 actual) : "city" ∈ actual := by
  apply h { name := "city", presence := .required, ty := .str }
  · simp [schema532]
  · rfl
example (actual : List String) (h : RequiredPresent schema532 actual) : "street_line1" ∈ actual := by
  apply h { name := "street_line1", presence := .required, ty := .str }
  · simp [schema532]
  · rfl
example (actual : List String) (h : RequiredPresent schema532 actual) : "street_line2" ∈ actual := by
  apply h { name := "street_line2", presence := .required, ty := .str }
  · simp [schema532]
  · rfl
example (actual : List String) (h : RequiredPresent schema532 actual) : "post_code" ∈ actual := by
  apply h { name := "post_code", presence := .required, ty := .str }
  · simp [schema532]
  · rfl

-- object OrderInfo
def schema533 : List Field := [
  { name := "name", presence := .optional, ty := .str },
  { name := "phone_number", presence := .optional, ty := .str },
  { name := "email", presence := .optional, ty := .str },
  { name := "shipping_address", presence := .optional, ty := (.reference "ShippingAddress") }
]

-- object ShippingOption
def schema534 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "title", presence := .required, ty := .str },
  { name := "prices", presence := .required, ty := (.array (.reference "LabeledPrice")) }
]
example (actual : List String) (h : RequiredPresent schema534 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema534]
  · rfl
example (actual : List String) (h : RequiredPresent schema534 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema534]
  · rfl
example (actual : List String) (h : RequiredPresent schema534 actual) : "prices" ∈ actual := by
  apply h { name := "prices", presence := .required, ty := (.array (.reference "LabeledPrice")) }
  · simp [schema534]
  · rfl

-- object SuccessfulPayment
def schema535 : List Field := [
  { name := "currency", presence := .required, ty := .str },
  { name := "total_amount", presence := .required, ty := .integer },
  { name := "invoice_payload", presence := .required, ty := .str },
  { name := "subscription_expiration_date", presence := .optional, ty := .integer },
  { name := "is_recurring", presence := .optional, ty := .trueOnly },
  { name := "is_first_recurring", presence := .optional, ty := .trueOnly },
  { name := "shipping_option_id", presence := .optional, ty := .str },
  { name := "order_info", presence := .optional, ty := (.reference "OrderInfo") },
  { name := "telegram_payment_charge_id", presence := .required, ty := .str },
  { name := "provider_payment_charge_id", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema535 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema535]
  · rfl
example (actual : List String) (h : RequiredPresent schema535 actual) : "total_amount" ∈ actual := by
  apply h { name := "total_amount", presence := .required, ty := .integer }
  · simp [schema535]
  · rfl
example (actual : List String) (h : RequiredPresent schema535 actual) : "invoice_payload" ∈ actual := by
  apply h { name := "invoice_payload", presence := .required, ty := .str }
  · simp [schema535]
  · rfl
example (actual : List String) (h : RequiredPresent schema535 actual) : "telegram_payment_charge_id" ∈ actual := by
  apply h { name := "telegram_payment_charge_id", presence := .required, ty := .str }
  · simp [schema535]
  · rfl
example (actual : List String) (h : RequiredPresent schema535 actual) : "provider_payment_charge_id" ∈ actual := by
  apply h { name := "provider_payment_charge_id", presence := .required, ty := .str }
  · simp [schema535]
  · rfl

-- object RefundedPayment
def schema536 : List Field := [
  { name := "currency", presence := .required, ty := .str },
  { name := "total_amount", presence := .required, ty := .integer },
  { name := "invoice_payload", presence := .required, ty := .str },
  { name := "telegram_payment_charge_id", presence := .required, ty := .str },
  { name := "provider_payment_charge_id", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema536 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema536]
  · rfl
example (actual : List String) (h : RequiredPresent schema536 actual) : "total_amount" ∈ actual := by
  apply h { name := "total_amount", presence := .required, ty := .integer }
  · simp [schema536]
  · rfl
example (actual : List String) (h : RequiredPresent schema536 actual) : "invoice_payload" ∈ actual := by
  apply h { name := "invoice_payload", presence := .required, ty := .str }
  · simp [schema536]
  · rfl
example (actual : List String) (h : RequiredPresent schema536 actual) : "telegram_payment_charge_id" ∈ actual := by
  apply h { name := "telegram_payment_charge_id", presence := .required, ty := .str }
  · simp [schema536]
  · rfl

-- object ShippingQuery
def schema537 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "invoice_payload", presence := .required, ty := .str },
  { name := "shipping_address", presence := .required, ty := (.reference "ShippingAddress") }
]
example (actual : List String) (h : RequiredPresent schema537 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema537]
  · rfl
example (actual : List String) (h : RequiredPresent schema537 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema537]
  · rfl
example (actual : List String) (h : RequiredPresent schema537 actual) : "invoice_payload" ∈ actual := by
  apply h { name := "invoice_payload", presence := .required, ty := .str }
  · simp [schema537]
  · rfl
example (actual : List String) (h : RequiredPresent schema537 actual) : "shipping_address" ∈ actual := by
  apply h { name := "shipping_address", presence := .required, ty := (.reference "ShippingAddress") }
  · simp [schema537]
  · rfl

-- object PreCheckoutQuery
def schema538 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "currency", presence := .required, ty := .str },
  { name := "total_amount", presence := .required, ty := .integer },
  { name := "invoice_payload", presence := .required, ty := .str },
  { name := "shipping_option_id", presence := .optional, ty := .str },
  { name := "order_info", presence := .optional, ty := (.reference "OrderInfo") }
]
example (actual : List String) (h : RequiredPresent schema538 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema538]
  · rfl
example (actual : List String) (h : RequiredPresent schema538 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema538]
  · rfl
example (actual : List String) (h : RequiredPresent schema538 actual) : "currency" ∈ actual := by
  apply h { name := "currency", presence := .required, ty := .str }
  · simp [schema538]
  · rfl
example (actual : List String) (h : RequiredPresent schema538 actual) : "total_amount" ∈ actual := by
  apply h { name := "total_amount", presence := .required, ty := .integer }
  · simp [schema538]
  · rfl
example (actual : List String) (h : RequiredPresent schema538 actual) : "invoice_payload" ∈ actual := by
  apply h { name := "invoice_payload", presence := .required, ty := .str }
  · simp [schema538]
  · rfl

-- object PaidMediaPurchased
def schema539 : List Field := [
  { name := "from", presence := .required, ty := (.reference "User") },
  { name := "paid_media_payload", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema539 actual) : "from" ∈ actual := by
  apply h { name := "from", presence := .required, ty := (.reference "User") }
  · simp [schema539]
  · rfl
example (actual : List String) (h : RequiredPresent schema539 actual) : "paid_media_payload" ∈ actual := by
  apply h { name := "paid_media_payload", presence := .required, ty := .str }
  · simp [schema539]
  · rfl

-- object RevenueWithdrawalStatePending
def schema540 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema540 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema540]
  · rfl

-- object RevenueWithdrawalStateSucceeded
def schema541 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "date", presence := .required, ty := .integer },
  { name := "url", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema541 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema541]
  · rfl
example (actual : List String) (h : RequiredPresent schema541 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema541]
  · rfl
example (actual : List String) (h : RequiredPresent schema541 actual) : "url" ∈ actual := by
  apply h { name := "url", presence := .required, ty := .str }
  · simp [schema541]
  · rfl

-- object RevenueWithdrawalStateFailed
def schema542 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema542 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema542]
  · rfl

-- object AffiliateInfo
def schema543 : List Field := [
  { name := "affiliate_user", presence := .optional, ty := (.reference "User") },
  { name := "affiliate_chat", presence := .optional, ty := (.reference "Chat") },
  { name := "commission_per_mille", presence := .required, ty := .integer },
  { name := "amount", presence := .required, ty := .integer },
  { name := "nanostar_amount", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema543 actual) : "commission_per_mille" ∈ actual := by
  apply h { name := "commission_per_mille", presence := .required, ty := .integer }
  · simp [schema543]
  · rfl
example (actual : List String) (h : RequiredPresent schema543 actual) : "amount" ∈ actual := by
  apply h { name := "amount", presence := .required, ty := .integer }
  · simp [schema543]
  · rfl

-- object TransactionPartnerUser
def schema544 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "transaction_type", presence := .required, ty := .str },
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "affiliate", presence := .optional, ty := (.reference "AffiliateInfo") },
  { name := "invoice_payload", presence := .optional, ty := .str },
  { name := "subscription_period", presence := .optional, ty := .integer },
  { name := "paid_media", presence := .optional, ty := (.array (.reference "PaidMedia")) },
  { name := "paid_media_payload", presence := .optional, ty := .str },
  { name := "gift", presence := .optional, ty := (.reference "Gift") },
  { name := "premium_subscription_duration", presence := .optional, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema544 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema544]
  · rfl
example (actual : List String) (h : RequiredPresent schema544 actual) : "transaction_type" ∈ actual := by
  apply h { name := "transaction_type", presence := .required, ty := .str }
  · simp [schema544]
  · rfl
example (actual : List String) (h : RequiredPresent schema544 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema544]
  · rfl

-- object TransactionPartnerChat
def schema545 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "chat", presence := .required, ty := (.reference "Chat") },
  { name := "gift", presence := .optional, ty := (.reference "Gift") }
]
example (actual : List String) (h : RequiredPresent schema545 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema545]
  · rfl
example (actual : List String) (h : RequiredPresent schema545 actual) : "chat" ∈ actual := by
  apply h { name := "chat", presence := .required, ty := (.reference "Chat") }
  · simp [schema545]
  · rfl

-- object TransactionPartnerAffiliateProgram
def schema546 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "sponsor_user", presence := .optional, ty := (.reference "User") },
  { name := "commission_per_mille", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema546 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema546]
  · rfl
example (actual : List String) (h : RequiredPresent schema546 actual) : "commission_per_mille" ∈ actual := by
  apply h { name := "commission_per_mille", presence := .required, ty := .integer }
  · simp [schema546]
  · rfl

-- object TransactionPartnerFragment
def schema547 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "withdrawal_state", presence := .optional, ty := (.reference "RevenueWithdrawalState") }
]
example (actual : List String) (h : RequiredPresent schema547 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema547]
  · rfl

-- object TransactionPartnerTelegramAds
def schema548 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema548 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema548]
  · rfl

-- object TransactionPartnerTelegramApi
def schema549 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "request_count", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema549 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema549]
  · rfl
example (actual : List String) (h : RequiredPresent schema549 actual) : "request_count" ∈ actual := by
  apply h { name := "request_count", presence := .required, ty := .integer }
  · simp [schema549]
  · rfl

-- object TransactionPartnerOther
def schema550 : List Field := [
  { name := "type", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema550 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema550]
  · rfl

-- object StarTransaction
def schema551 : List Field := [
  { name := "id", presence := .required, ty := .str },
  { name := "amount", presence := .required, ty := .integer },
  { name := "nanostar_amount", presence := .optional, ty := .integer },
  { name := "date", presence := .required, ty := .integer },
  { name := "source", presence := .optional, ty := (.reference "TransactionPartner") },
  { name := "receiver", presence := .optional, ty := (.reference "TransactionPartner") }
]
example (actual : List String) (h : RequiredPresent schema551 actual) : "id" ∈ actual := by
  apply h { name := "id", presence := .required, ty := .str }
  · simp [schema551]
  · rfl
example (actual : List String) (h : RequiredPresent schema551 actual) : "amount" ∈ actual := by
  apply h { name := "amount", presence := .required, ty := .integer }
  · simp [schema551]
  · rfl
example (actual : List String) (h : RequiredPresent schema551 actual) : "date" ∈ actual := by
  apply h { name := "date", presence := .required, ty := .integer }
  · simp [schema551]
  · rfl

-- object StarTransactions
def schema552 : List Field := [
  { name := "transactions", presence := .required, ty := (.array (.reference "StarTransaction")) }
]
example (actual : List String) (h : RequiredPresent schema552 actual) : "transactions" ∈ actual := by
  apply h { name := "transactions", presence := .required, ty := (.array (.reference "StarTransaction")) }
  · simp [schema552]
  · rfl

-- object PassportData
def schema553 : List Field := [
  { name := "data", presence := .required, ty := (.array (.reference "EncryptedPassportElement")) },
  { name := "credentials", presence := .required, ty := (.reference "EncryptedCredentials") }
]
example (actual : List String) (h : RequiredPresent schema553 actual) : "data" ∈ actual := by
  apply h { name := "data", presence := .required, ty := (.array (.reference "EncryptedPassportElement")) }
  · simp [schema553]
  · rfl
example (actual : List String) (h : RequiredPresent schema553 actual) : "credentials" ∈ actual := by
  apply h { name := "credentials", presence := .required, ty := (.reference "EncryptedCredentials") }
  · simp [schema553]
  · rfl

-- object PassportFile
def schema554 : List Field := [
  { name := "file_id", presence := .required, ty := .str },
  { name := "file_unique_id", presence := .required, ty := .str },
  { name := "file_size", presence := .required, ty := .integer },
  { name := "file_date", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema554 actual) : "file_id" ∈ actual := by
  apply h { name := "file_id", presence := .required, ty := .str }
  · simp [schema554]
  · rfl
example (actual : List String) (h : RequiredPresent schema554 actual) : "file_unique_id" ∈ actual := by
  apply h { name := "file_unique_id", presence := .required, ty := .str }
  · simp [schema554]
  · rfl
example (actual : List String) (h : RequiredPresent schema554 actual) : "file_size" ∈ actual := by
  apply h { name := "file_size", presence := .required, ty := .integer }
  · simp [schema554]
  · rfl
example (actual : List String) (h : RequiredPresent schema554 actual) : "file_date" ∈ actual := by
  apply h { name := "file_date", presence := .required, ty := .integer }
  · simp [schema554]
  · rfl

-- object EncryptedPassportElement
def schema555 : List Field := [
  { name := "type", presence := .required, ty := .str },
  { name := "data", presence := .optional, ty := .str },
  { name := "phone_number", presence := .optional, ty := .str },
  { name := "email", presence := .optional, ty := .str },
  { name := "files", presence := .optional, ty := (.array (.reference "PassportFile")) },
  { name := "front_side", presence := .optional, ty := (.reference "PassportFile") },
  { name := "reverse_side", presence := .optional, ty := (.reference "PassportFile") },
  { name := "selfie", presence := .optional, ty := (.reference "PassportFile") },
  { name := "translation", presence := .optional, ty := (.array (.reference "PassportFile")) },
  { name := "hash", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema555 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema555]
  · rfl
example (actual : List String) (h : RequiredPresent schema555 actual) : "hash" ∈ actual := by
  apply h { name := "hash", presence := .required, ty := .str }
  · simp [schema555]
  · rfl

-- object EncryptedCredentials
def schema556 : List Field := [
  { name := "data", presence := .required, ty := .str },
  { name := "hash", presence := .required, ty := .str },
  { name := "secret", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema556 actual) : "data" ∈ actual := by
  apply h { name := "data", presence := .required, ty := .str }
  · simp [schema556]
  · rfl
example (actual : List String) (h : RequiredPresent schema556 actual) : "hash" ∈ actual := by
  apply h { name := "hash", presence := .required, ty := .str }
  · simp [schema556]
  · rfl
example (actual : List String) (h : RequiredPresent schema556 actual) : "secret" ∈ actual := by
  apply h { name := "secret", presence := .required, ty := .str }
  · simp [schema556]
  · rfl

-- method setPassportDataErrors
def schema557 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "errors", presence := .required, ty := (.array (.reference "PassportElementError")) }
]
example (actual : List String) (h : RequiredPresent schema557 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema557]
  · rfl
example (actual : List String) (h : RequiredPresent schema557 actual) : "errors" ∈ actual := by
  apply h { name := "errors", presence := .required, ty := (.array (.reference "PassportElementError")) }
  · simp [schema557]
  · rfl

-- object PassportElementErrorDataField
def schema558 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "field_name", presence := .required, ty := .str },
  { name := "data_hash", presence := .required, ty := .str },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema558 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema558]
  · rfl
example (actual : List String) (h : RequiredPresent schema558 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema558]
  · rfl
example (actual : List String) (h : RequiredPresent schema558 actual) : "field_name" ∈ actual := by
  apply h { name := "field_name", presence := .required, ty := .str }
  · simp [schema558]
  · rfl
example (actual : List String) (h : RequiredPresent schema558 actual) : "data_hash" ∈ actual := by
  apply h { name := "data_hash", presence := .required, ty := .str }
  · simp [schema558]
  · rfl
example (actual : List String) (h : RequiredPresent schema558 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema558]
  · rfl

-- object PassportElementErrorFrontSide
def schema559 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "file_hash", presence := .required, ty := .str },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema559 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema559]
  · rfl
example (actual : List String) (h : RequiredPresent schema559 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema559]
  · rfl
example (actual : List String) (h : RequiredPresent schema559 actual) : "file_hash" ∈ actual := by
  apply h { name := "file_hash", presence := .required, ty := .str }
  · simp [schema559]
  · rfl
example (actual : List String) (h : RequiredPresent schema559 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema559]
  · rfl

-- object PassportElementErrorReverseSide
def schema560 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "file_hash", presence := .required, ty := .str },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema560 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema560]
  · rfl
example (actual : List String) (h : RequiredPresent schema560 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema560]
  · rfl
example (actual : List String) (h : RequiredPresent schema560 actual) : "file_hash" ∈ actual := by
  apply h { name := "file_hash", presence := .required, ty := .str }
  · simp [schema560]
  · rfl
example (actual : List String) (h : RequiredPresent schema560 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema560]
  · rfl

-- object PassportElementErrorSelfie
def schema561 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "file_hash", presence := .required, ty := .str },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema561 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema561]
  · rfl
example (actual : List String) (h : RequiredPresent schema561 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema561]
  · rfl
example (actual : List String) (h : RequiredPresent schema561 actual) : "file_hash" ∈ actual := by
  apply h { name := "file_hash", presence := .required, ty := .str }
  · simp [schema561]
  · rfl
example (actual : List String) (h : RequiredPresent schema561 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema561]
  · rfl

-- object PassportElementErrorFile
def schema562 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "file_hash", presence := .required, ty := .str },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema562 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema562]
  · rfl
example (actual : List String) (h : RequiredPresent schema562 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema562]
  · rfl
example (actual : List String) (h : RequiredPresent schema562 actual) : "file_hash" ∈ actual := by
  apply h { name := "file_hash", presence := .required, ty := .str }
  · simp [schema562]
  · rfl
example (actual : List String) (h : RequiredPresent schema562 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema562]
  · rfl

-- object PassportElementErrorFiles
def schema563 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "file_hashes", presence := .required, ty := (.array .str) },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema563 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema563]
  · rfl
example (actual : List String) (h : RequiredPresent schema563 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema563]
  · rfl
example (actual : List String) (h : RequiredPresent schema563 actual) : "file_hashes" ∈ actual := by
  apply h { name := "file_hashes", presence := .required, ty := (.array .str) }
  · simp [schema563]
  · rfl
example (actual : List String) (h : RequiredPresent schema563 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema563]
  · rfl

-- object PassportElementErrorTranslationFile
def schema564 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "file_hash", presence := .required, ty := .str },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema564 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema564]
  · rfl
example (actual : List String) (h : RequiredPresent schema564 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema564]
  · rfl
example (actual : List String) (h : RequiredPresent schema564 actual) : "file_hash" ∈ actual := by
  apply h { name := "file_hash", presence := .required, ty := .str }
  · simp [schema564]
  · rfl
example (actual : List String) (h : RequiredPresent schema564 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema564]
  · rfl

-- object PassportElementErrorTranslationFiles
def schema565 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "file_hashes", presence := .required, ty := (.array .str) },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema565 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema565]
  · rfl
example (actual : List String) (h : RequiredPresent schema565 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema565]
  · rfl
example (actual : List String) (h : RequiredPresent schema565 actual) : "file_hashes" ∈ actual := by
  apply h { name := "file_hashes", presence := .required, ty := (.array .str) }
  · simp [schema565]
  · rfl
example (actual : List String) (h : RequiredPresent schema565 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema565]
  · rfl

-- object PassportElementErrorUnspecified
def schema566 : List Field := [
  { name := "source", presence := .required, ty := .str },
  { name := "type", presence := .required, ty := .str },
  { name := "element_hash", presence := .required, ty := .str },
  { name := "message", presence := .required, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema566 actual) : "source" ∈ actual := by
  apply h { name := "source", presence := .required, ty := .str }
  · simp [schema566]
  · rfl
example (actual : List String) (h : RequiredPresent schema566 actual) : "type" ∈ actual := by
  apply h { name := "type", presence := .required, ty := .str }
  · simp [schema566]
  · rfl
example (actual : List String) (h : RequiredPresent schema566 actual) : "element_hash" ∈ actual := by
  apply h { name := "element_hash", presence := .required, ty := .str }
  · simp [schema566]
  · rfl
example (actual : List String) (h : RequiredPresent schema566 actual) : "message" ∈ actual := by
  apply h { name := "message", presence := .required, ty := .str }
  · simp [schema566]
  · rfl

-- method sendGame
def schema567 : List Field := [
  { name := "business_connection_id", presence := .optional, ty := .str },
  { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) },
  { name := "message_thread_id", presence := .optional, ty := .integer },
  { name := "game_short_name", presence := .required, ty := .str },
  { name := "disable_notification", presence := .optional, ty := .bool },
  { name := "protect_content", presence := .optional, ty := .bool },
  { name := "allow_paid_broadcast", presence := .optional, ty := .bool },
  { name := "message_effect_id", presence := .optional, ty := .str },
  { name := "reply_parameters", presence := .optional, ty := (.reference "ReplyParameters") },
  { name := "reply_markup", presence := .optional, ty := (.reference "InlineKeyboardMarkup") }
]
example (actual : List String) (h : RequiredPresent schema567 actual) : "chat_id" ∈ actual := by
  apply h { name := "chat_id", presence := .required, ty := (.union [.integer, .str]) }
  · simp [schema567]
  · rfl
example (actual : List String) (h : RequiredPresent schema567 actual) : "game_short_name" ∈ actual := by
  apply h { name := "game_short_name", presence := .required, ty := .str }
  · simp [schema567]
  · rfl

-- object Game
def schema568 : List Field := [
  { name := "title", presence := .required, ty := .str },
  { name := "description", presence := .required, ty := .str },
  { name := "photo", presence := .required, ty := (.array (.reference "PhotoSize")) },
  { name := "text", presence := .optional, ty := .str },
  { name := "text_entities", presence := .optional, ty := (.array (.reference "MessageEntity")) },
  { name := "animation", presence := .optional, ty := (.reference "Animation") }
]
example (actual : List String) (h : RequiredPresent schema568 actual) : "title" ∈ actual := by
  apply h { name := "title", presence := .required, ty := .str }
  · simp [schema568]
  · rfl
example (actual : List String) (h : RequiredPresent schema568 actual) : "description" ∈ actual := by
  apply h { name := "description", presence := .required, ty := .str }
  · simp [schema568]
  · rfl
example (actual : List String) (h : RequiredPresent schema568 actual) : "photo" ∈ actual := by
  apply h { name := "photo", presence := .required, ty := (.array (.reference "PhotoSize")) }
  · simp [schema568]
  · rfl

-- method setGameScore
def schema569 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "score", presence := .required, ty := .integer },
  { name := "force", presence := .optional, ty := .bool },
  { name := "disable_edit_message", presence := .optional, ty := .bool },
  { name := "chat_id", presence := .optional, ty := .integer },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema569 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema569]
  · rfl
example (actual : List String) (h : RequiredPresent schema569 actual) : "score" ∈ actual := by
  apply h { name := "score", presence := .required, ty := .integer }
  · simp [schema569]
  · rfl

-- method getGameHighScores
def schema570 : List Field := [
  { name := "user_id", presence := .required, ty := .integer },
  { name := "chat_id", presence := .optional, ty := .integer },
  { name := "message_id", presence := .optional, ty := .integer },
  { name := "inline_message_id", presence := .optional, ty := .str }
]
example (actual : List String) (h : RequiredPresent schema570 actual) : "user_id" ∈ actual := by
  apply h { name := "user_id", presence := .required, ty := .integer }
  · simp [schema570]
  · rfl

-- object GameHighScore
def schema571 : List Field := [
  { name := "position", presence := .required, ty := .integer },
  { name := "user", presence := .required, ty := (.reference "User") },
  { name := "score", presence := .required, ty := .integer }
]
example (actual : List String) (h : RequiredPresent schema571 actual) : "position" ∈ actual := by
  apply h { name := "position", presence := .required, ty := .integer }
  · simp [schema571]
  · rfl
example (actual : List String) (h : RequiredPresent schema571 actual) : "user" ∈ actual := by
  apply h { name := "user", presence := .required, ty := (.reference "User") }
  · simp [schema571]
  · rfl
example (actual : List String) (h : RequiredPresent schema571 actual) : "score" ∈ actual := by
  apply h { name := "score", presence := .required, ty := .integer }
  · simp [schema571]
  · rfl

end DocContract
