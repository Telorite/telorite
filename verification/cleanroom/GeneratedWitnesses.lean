import TelegramIdentity
open TelegramCleanroom

-- human_a__no_reply__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), .unknown, none⟩ := by decide
-- human_a__no_reply__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 41), none⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), .unknown, .unknown, none⟩ := by decide
-- human_a__human_a__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), (.user 41), (some (41, 41))⟩ := by decide
-- human_a__human_a__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), .unknown, (.user 41), none⟩ := by decide
-- human_a__human_b_wide_id__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), (.user 4294967297), (some (41, 4294967297))⟩ := by decide
-- human_a__human_b_wide_id__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), .unknown, (.user 4294967297), none⟩ := by decide
-- human_a__actual_bot__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), (.user 43), (some (41, 43))⟩ := by decide
-- human_a__actual_bot__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), .unknown, (.user 43), none⟩ := by decide
-- human_a__anonymous_admin__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), (.chat (-1000000000123)), none⟩ := by decide
-- human_a__anonymous_admin__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- human_a__anonymous_alt__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), (.chat (-1000000000123)), none⟩ := by decide
-- human_a__anonymous_alt__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- human_a__send_as_channel__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), (.chat (-1000000000789)), none⟩ := by decide
-- human_a__send_as_channel__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 41), none⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), .unknown, (.chat (-1000000000789)), none⟩ := by decide
-- human_b_wide_id__no_reply__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), (.user 4294967297), .unknown, none⟩ := by decide
-- human_b_wide_id__no_reply__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), .unknown, .unknown, none⟩ := by decide
-- human_b_wide_id__human_a__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), (.user 4294967297), (.user 41), (some (4294967297, 41))⟩ := by decide
-- human_b_wide_id__human_a__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), .unknown, (.user 41), none⟩ := by decide
-- human_b_wide_id__human_b_wide_id__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), (.user 4294967297), (.user 4294967297), (some (4294967297, 4294967297))⟩ := by decide
-- human_b_wide_id__human_b_wide_id__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), .unknown, (.user 4294967297), none⟩ := by decide
-- human_b_wide_id__actual_bot__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), (.user 4294967297), (.user 43), (some (4294967297, 43))⟩ := by decide
-- human_b_wide_id__actual_bot__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), .unknown, (.user 43), none⟩ := by decide
-- human_b_wide_id__anonymous_admin__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), (.user 4294967297), (.chat (-1000000000123)), none⟩ := by decide
-- human_b_wide_id__anonymous_admin__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- human_b_wide_id__anonymous_alt__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), (.user 4294967297), (.chat (-1000000000123)), none⟩ := by decide
-- human_b_wide_id__anonymous_alt__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- human_b_wide_id__send_as_channel__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), (.user 4294967297), (.chat (-1000000000789)), none⟩ := by decide
-- human_b_wide_id__send_as_channel__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 4294967297), none⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 4294967297), .unknown, (.chat (-1000000000789)), none⟩ := by decide
-- actual_bot__no_reply__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 43), none⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), (.user 43), .unknown, none⟩ := by decide
-- actual_bot__no_reply__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 43), none⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), .unknown, .unknown, none⟩ := by decide
-- actual_bot__human_a__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), (.user 43), (.user 41), (some (43, 41))⟩ := by decide
-- actual_bot__human_a__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), .unknown, (.user 41), none⟩ := by decide
-- actual_bot__human_b_wide_id__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), (.user 43), (.user 4294967297), (some (43, 4294967297))⟩ := by decide
-- actual_bot__human_b_wide_id__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), .unknown, (.user 4294967297), none⟩ := by decide
-- actual_bot__actual_bot__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), (.user 43), (.user 43), (some (43, 43))⟩ := by decide
-- actual_bot__actual_bot__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), .unknown, (.user 43), none⟩ := by decide
-- actual_bot__anonymous_admin__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), (.user 43), (.chat (-1000000000123)), none⟩ := by decide
-- actual_bot__anonymous_admin__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- actual_bot__anonymous_alt__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), (.user 43), (.chat (-1000000000123)), none⟩ := by decide
-- actual_bot__anonymous_alt__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- actual_bot__send_as_channel__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), (.user 43), (.chat (-1000000000789)), none⟩ := by decide
-- actual_bot__send_as_channel__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 43), none⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 43), .unknown, (.chat (-1000000000789)), none⟩ := by decide
-- anonymous_admin__no_reply__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), .unknown, none⟩ := by decide
-- anonymous_admin__no_reply__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, .unknown, none⟩ := by decide
-- anonymous_admin__human_a__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.user 41), none⟩ := by decide
-- anonymous_admin__human_a__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.user 41), none⟩ := by decide
-- anonymous_admin__human_b_wide_id__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.user 4294967297), none⟩ := by decide
-- anonymous_admin__human_b_wide_id__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.user 4294967297), none⟩ := by decide
-- anonymous_admin__actual_bot__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.user 43), none⟩ := by decide
-- anonymous_admin__actual_bot__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.user 43), none⟩ := by decide
-- anonymous_admin__anonymous_admin__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.chat (-1000000000123)), none⟩ := by decide
-- anonymous_admin__anonymous_admin__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- anonymous_admin__anonymous_alt__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.chat (-1000000000123)), none⟩ := by decide
-- anonymous_admin__anonymous_alt__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- anonymous_admin__send_as_channel__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.chat (-1000000000789)), none⟩ := by decide
-- anonymous_admin__send_as_channel__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000123))⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.chat (-1000000000789)), none⟩ := by decide
-- anonymous_alt__no_reply__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), .unknown, none⟩ := by decide
-- anonymous_alt__no_reply__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, .unknown, none⟩ := by decide
-- anonymous_alt__human_a__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.user 41), none⟩ := by decide
-- anonymous_alt__human_a__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.user 41), none⟩ := by decide
-- anonymous_alt__human_b_wide_id__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.user 4294967297), none⟩ := by decide
-- anonymous_alt__human_b_wide_id__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.user 4294967297), none⟩ := by decide
-- anonymous_alt__actual_bot__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.user 43), none⟩ := by decide
-- anonymous_alt__actual_bot__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.user 43), none⟩ := by decide
-- anonymous_alt__anonymous_admin__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.chat (-1000000000123)), none⟩ := by decide
-- anonymous_alt__anonymous_admin__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- anonymous_alt__anonymous_alt__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.chat (-1000000000123)), none⟩ := by decide
-- anonymous_alt__anonymous_alt__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- anonymous_alt__send_as_channel__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), (.chat (-1000000000123)), (.chat (-1000000000789)), none⟩ := by decide
-- anonymous_alt__send_as_channel__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 136817688), (some (-1000000000123))⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000123)), .unknown, (.chat (-1000000000789)), none⟩ := by decide
-- send_as_channel__no_reply__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), .unknown, none⟩ := by decide
-- send_as_channel__no_reply__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), .unknown, .unknown, none⟩ := by decide
-- send_as_channel__human_a__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), (.user 41), none⟩ := by decide
-- send_as_channel__human_a__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 41), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), .unknown, (.user 41), none⟩ := by decide
-- send_as_channel__human_b_wide_id__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), (.user 4294967297), none⟩ := by decide
-- send_as_channel__human_b_wide_id__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 4294967297), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), .unknown, (.user 4294967297), none⟩ := by decide
-- send_as_channel__actual_bot__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), (.user 43), none⟩ := by decide
-- send_as_channel__actual_bot__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 43), none⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), .unknown, (.user 43), none⟩ := by decide
-- send_as_channel__anonymous_admin__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), (.chat (-1000000000123)), none⟩ := by decide
-- send_as_channel__anonymous_admin__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 1087968824), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- send_as_channel__anonymous_alt__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), (.chat (-1000000000123)), none⟩ := by decide
-- send_as_channel__anonymous_alt__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 136817688), (some (-1000000000123))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), .unknown, (.chat (-1000000000123)), none⟩ := by decide
-- send_as_channel__send_as_channel__new
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), (.chat (-1000000000789)), none⟩ := by decide
-- send_as_channel__send_as_channel__edit
example : observe (.edited ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, (some ⟨(some 1087968824), (some (-1000000000789))⟩)⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), .unknown, (.chat (-1000000000789)), none⟩ := by decide
-- different_chat_same_local_id
example : observe (.posted ⟨(-1000000000456), 17, ⟨(some 41), none⟩, none⟩) = ⟨(some ⟨(-1000000000456), 17⟩), (.user 41), (.user 41), .unknown, none⟩ := by decide
-- private_author
example : observe (.posted ⟨41, 17, ⟨(some 41), none⟩, none⟩) = ⟨(some ⟨41, 17⟩), (.user 41), (.user 41), .unknown, none⟩ := by decide
-- channel_sender_without_from
example : observe (.posted ⟨(-1000000000789), 17, ⟨none, (some (-1000000000789))⟩, none⟩) = ⟨(some ⟨(-1000000000789), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), .unknown, none⟩ := by decide
-- channel_sender_without_from__edit
example : observe (.edited ⟨(-1000000000789), 17, ⟨none, (some (-1000000000789))⟩, none⟩) = ⟨(some ⟨(-1000000000789), 17⟩), (.chat (-1000000000789)), .unknown, .unknown, none⟩ := by decide
-- channel_no_identifiable_sender
example : observe (.posted ⟨(-1000000000789), 17, ⟨none, none⟩, none⟩) = ⟨(some ⟨(-1000000000789), 17⟩), .unknown, .unknown, .unknown, none⟩ := by decide
-- channel_no_identifiable_sender__edit
example : observe (.edited ⟨(-1000000000789), 17, ⟨none, none⟩, none⟩) = ⟨(some ⟨(-1000000000789), 17⟩), .unknown, .unknown, .unknown, none⟩ := by decide
-- linked_channel_auto_forward
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 1087968824), (some (-1000000000789))⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.chat (-1000000000789)), (.chat (-1000000000789)), .unknown, none⟩ := by decide
-- forward_origin_is_not_author
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), .unknown, none⟩ := by decide
-- external_reply_does_not_invent_direct_author
example : observe (.posted ⟨(-1000000000123), 17, ⟨(some 41), none⟩, none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), (.user 41), (.user 41), .unknown, none⟩ := by decide
-- ephemeral_no_durable_key
example : observe (.posted ⟨41, 0, ⟨(some 41), none⟩, none⟩) = ⟨none, (.user 41), (.user 41), .unknown, none⟩ := by decide
-- reaction_user_added
example : observe (.reaction (-1000000000123) 17 ⟨(some 4294967297), none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), .unknown, (.user 4294967297), .unknown, none⟩ := by decide
-- reaction_user_removed
example : observe (.reaction (-1000000000123) 17 ⟨(some 4294967297), none⟩) = ⟨(some ⟨(-1000000000123), 17⟩), .unknown, (.user 4294967297), .unknown, none⟩ := by decide
-- reaction_anonymous_added
example : observe (.reaction (-1000000000123) 17 ⟨none, (some (-1000000000789))⟩) = ⟨(some ⟨(-1000000000123), 17⟩), .unknown, (.chat (-1000000000789)), .unknown, none⟩ := by decide
-- reaction_anonymous_removed
example : observe (.reaction (-1000000000123) 17 ⟨none, (some (-1000000000789))⟩) = ⟨(some ⟨(-1000000000123), 17⟩), .unknown, (.chat (-1000000000789)), .unknown, none⟩ := by decide
-- anonymous_reaction_aggregate
example : observe (.reactionCount (-1000000000789) 17) = ⟨(some ⟨(-1000000000789), 17⟩), .unknown, .unknown, .unknown, none⟩ := by decide
-- admin_vs_member
example : observe (.memberChange 41 4294967297) = ⟨none, .unknown, (.user 41), (.user 4294967297), none⟩ := by decide
-- self_join
example : observe (.memberChange 41 41) = ⟨none, .unknown, (.user 41), (.user 41), none⟩ := by decide
-- bot_subject
example : observe (.memberChange 41 43) = ⟨none, .unknown, (.user 41), (.user 43), none⟩ := by decide
