use crate::codegen::schema::{Doc, Schema, Type};

pub fn patch_schema(mut schema: Schema) -> Schema {
    fn check(l: &Option<&str>, r: &str) -> bool {
        l.map(|m| r == m).unwrap_or(true)
    }

    for method in &mut schema.methods {
        method.params.iter_mut().map(|p| &mut p.name).for_each(escape_kw);
    }

    for (key, patch) in DOC_PATCHES {
        let mut matched = 0;
        for method in &mut schema.methods {
            match key {
                Target::Field { method_name: m, field_name: f } => {
                    if check(m, &method.names.0) {
                        for param in method.params.iter_mut().filter(|p| check(f, &p.name)) {
                            matched += 1;
                            param.descr.patch(patch, *key);
                        }
                    }
                }
                Target::Any { method_name: m } => {
                    if check(m, &method.names.0) {
                        method.doc.patch(patch, *key);
                        for param in &mut method.params {
                            param.descr.patch(patch, *key);
                        }
                    }
                }
            }
        }
        if key.is_exact() {
            assert_eq!(matched, 1, "Patch error: {key:?} must match exactly one document");
        }
    }

    schema
}

static DOC_PATCHES: &[(Target, Patch)] = &[
    (
        Target::Any { method_name: None },
        Patch::ReplaceLink {
            name: "More info on Sending Files »",
            value: "crate::types::InputFile",
        },
    ),
    (
        Target::Field {
            method_name: Some("sendChatAction"),
            field_name: Some("action"),
        },
        Patch::ReplaceLink {
            name: "text messages",
            value: "crate::payloads::SendMessage",
        },
    ),
    (
        Target::Field {
            method_name: Some("sendChatAction"),
            field_name: Some("action"),
        },
        Patch::ReplaceLink {
            name: "photos",
            value: "crate::payloads::SendPhoto",
        },
    ),
    (
        Target::Field {
            method_name: Some("sendChatAction"),
            field_name: Some("action"),
        },
        Patch::ReplaceLink {
            name: "videos",
            value: "crate::payloads::SendVideo",
        },
    ),
    (
        Target::Field {
            method_name: Some("sendChatAction"),
            field_name: Some("action"),
        },
        Patch::ReplaceLink {
            name: "voice notes",
            value: "crate::payloads::SendVoice",
        },
    ),
    (
        Target::Field {
            method_name: Some("sendChatAction"),
            field_name: Some("action"),
        },
        Patch::ReplaceLink {
            name: "general files",
            value: "crate::payloads::SendDocument",
        },
    ),
    (
        Target::Field {
            method_name: Some("sendChatAction"),
            field_name: Some("action"),
        },
        Patch::ReplaceLink {
            name: "location data",
            value: "crate::payloads::SendLocation",
        },
    ),
    (
        Target::Field {
            method_name: Some("sendChatAction"),
            field_name: Some("action"),
        },
        Patch::ReplaceLink {
            name: "video notes",
            value: "crate::payloads::SendVideoNote",
        },
    ),
    (
        Target::Field {
            method_name: Some("sendChatAction"),
            field_name: Some("action"),
        },
        Patch::ReplaceLink {
            name: "stickers",
            value: "crate::payloads::SendSticker",
        },
    ),
    (
        Target::Any { method_name: None },
        Patch::Custom(intra_links),
    ),
    // FIXME: returns
];

#[derive(Debug, Clone, Copy)]
enum Target<'a> {
    Any { method_name: Option<&'a str> },
    Field { method_name: Option<&'a str>, field_name: Option<&'a str> },
}

impl Target<'_> {
    fn is_exact(&self) -> bool {
        match self {
            Target::Field { method_name, field_name } => {
                method_name.is_some() && field_name.is_some()
            }
            Target::Any { method_name: _ } => false,
        }
    }
}

enum Patch<'a> {
    ReplaceLink { name: &'a str, value: &'a str },
    Custom(fn(&mut Doc)),
}

impl Doc {
    fn patch(&mut self, patch: &Patch, key: Target) {
        match patch {
            Patch::ReplaceLink { name, value } => {
                if let Some(link) = self.md_links.get_mut(*name) {
                    link.clear();
                    *link += *value;
                } else if key.is_exact() {
                    panic!("Patch error: {key:?} doesn't have link {name}");
                }
            }
            Patch::Custom(f) => f(self),
        }
    }
}

fn intra_links(doc: &mut Doc) {
    let mut repls_t = Vec::new();
    let mut repls_m = Vec::new();

    doc.md_links
        .iter_mut()
        .filter(|(k, v)| {
            v.starts_with("https://core.telegram.org/bots/api#")
                && !k.contains(&['-', '_', '.', ' '][..])
        })
        .for_each(|(k, v)| {
            if let Some(c) = k.chars().next() {
                match () {
                    _ if k == "games" => {}
                    _ if k == "unbanned" => *v = String::from("crate::payloads::UnbanChatMember"),
                    _ if c.is_lowercase() && !["update"].contains(&&**k) => {
                        repls_m.push(k.clone());
                        *v = format!("crate::payloads::{}", to_uppercase(k));
                    }
                    _ => {
                        repls_t.push(k.clone());
                        *v = format!("crate::types::{k}");
                    }
                }
            }
        });

    for repl in repls_t {
        if let Some(value) = doc.md_links.swap_remove(repl.as_str()) {
            doc.md = doc.md.replace(format!("[{repl}]").as_str(), &format!("[`{repl}`]"));
            doc.md_links.insert(format!("`{repl}`"), value);
        }
    }

    for repl in repls_m {
        if let Some(value) = doc.md_links.swap_remove(repl.as_str()) {
            let repln = to_uppercase(&repl);
            doc.md = doc.md.replace(format!("[{repl}]").as_str(), &format!("[`{repln}`]"));
            doc.md_links.insert(format!("`{repln}`"), value);
        }
    }
}

pub(crate) fn escape_kw(s: &mut String) {
    if ["type"].contains(&s.as_str()) {
        *s = format!("{s}_");
    }
}

fn to_uppercase(s: &str) -> String {
    let mut chars = s.chars();
    format!("{}{}", chars.next().unwrap().to_uppercase(), chars.as_str())
}

pub(crate) fn patch_ty(mut schema: Schema) -> Schema {
    // URLs
    patch_types(&mut schema, Type::String, Type::Url, &[("set_webhook", "url")]);

    patch_types(
        &mut schema,
        Type::Option(Box::new(Type::String)),
        Type::Option(Box::new(Type::Url)),
        &[("answer_callback_query", "url"), ("send_invoice", "photo_url")],
    );

    // Dates
    patch_types(
        &mut schema,
        Type::Option(Box::new(Type::u64)),
        Type::Option(Box::new(Type::DateTime)),
        &[
            ("send_poll", "close_date"),
            ("ban_chat_member", "until_date"),
            ("kick_chat_member", "until_date"),
            ("restrict_chat_member", "until_date"),
            ("approve_suggested_post", "send_date"),
        ],
    );
    patch_types(
        &mut schema,
        Type::Option(Box::new(Type::i64)),
        Type::Option(Box::new(Type::DateTime)),
        &[
            ("create_chat_invite_link", "expire_date"),
            ("edit_chat_invite_link", "expire_date"),
            ("set_user_emoji_status", "emoji_status_expiration_date"),
        ],
    );

    schema
}

fn patch_types(schema: &mut Schema, from: Type, to: Type, list: &[(&str, &str)]) {
    // URLs
    for &(method, param) in list {
        let m = schema
            .methods
            .iter_mut()
            .find(|m| m.names.2 == method)
            .expect("Couldn't find method for patching");

        let p = m
            .params
            .iter_mut()
            .find(|p| p.name == param)
            .expect("Couldn't find parameter for patching");

        assert_eq!(p.ty, from, "{method}::{param}");
        p.ty = to.clone();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codegen::schema_from_ir;

    fn action_param(schema: &mut Schema) -> &mut crate::codegen::schema::Param {
        schema
            .methods
            .iter_mut()
            .find(|method| method.names.0 == "sendChatAction")
            .unwrap()
            .params
            .iter_mut()
            .find(|param| param.name == "action")
            .unwrap()
    }

    #[test]
    #[should_panic(expected = "must match exactly one document")]
    fn exact_patch_rejects_missing_method() {
        let mut schema = schema_from_ir::build();
        schema.methods.retain(|method| method.names.0 != "sendChatAction");
        patch_schema(schema);
    }

    #[test]
    #[should_panic(expected = "must match exactly one document")]
    fn exact_patch_rejects_missing_parameter() {
        let mut schema = schema_from_ir::build();
        action_param(&mut schema).name = "renamed_action".into();
        patch_schema(schema);
    }

    #[test]
    #[should_panic(expected = "must match exactly one document")]
    fn exact_patch_rejects_duplicate_document() {
        let mut schema = schema_from_ir::build();
        let method = schema
            .methods
            .iter()
            .find(|method| method.names.0 == "sendChatAction")
            .unwrap()
            .clone();
        schema.methods.push(method);
        patch_schema(schema);
    }

    #[test]
    #[should_panic(expected = "doesn't have link")]
    fn exact_patch_rejects_missing_link() {
        let mut schema = schema_from_ir::build();
        assert!(action_param(&mut schema).descr.md_links.shift_remove("text messages").is_some());
        patch_schema(schema);
    }

    #[test]
    fn wildcard_patch_allows_missing_link() {
        let mut doc = Doc { md: String::new(), md_links: Default::default() };
        doc.patch(
            &Patch::ReplaceLink { name: "absent", value: "crate::types::InputFile" },
            Target::Any { method_name: None },
        );
        assert!(doc.md_links.is_empty());
    }
}
