# Telorite

**Фреймворк для Telegram-ботов на Rust, основанный на [Teloxide](https://github.com/teloxide/teloxide).**

Начни с одного асинхронного обработчика. Когда бот вырастет, добавляй
типизированную маршрутизацию, хранение состояния и общую очередь отправки,
не переписывая приём обновлений и отправку ответов.

[Быстрый старт](#быстрый-старт) · [Руководство](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md) · [Примеры](https://github.com/Telorite/telorite/tree/next/crates/teloxide/examples) · [Аудит Bot API 10.5](https://github.com/Telorite/telorite/blob/next/docs/bot-api-10.5/README.md) · [English](https://github.com/Telorite/telorite/blob/next/README.md)

## Что нового в 0.21

Telorite 0.21.0 опубликован на crates.io. Быстрый старт использует эту
стабильную линейку. Следующее совместимое обновление описано в
[черновике 0.21.1](docs/releases/0.21.1.md).
В кандидате добавлены опциональные операции над событиями и надёжный приём
polling, исправлена валидация платежей и доступа управляемых ботов,
подготовлена горячая перезагрузка dptree. Новые версии пока не опубликованы;
пример установки остаётся на 0.21.0.

| Область | Что изменилось |
| --- | --- |
| **Telegram Bot API 10.5** | Типизированные запросы и обновления: настройки бота, Rich-сообщения и Inline Rich, кнопка Stop для черновиков и редактирование ephemeral-сообщений. В руководствах описаны HTML-виджеты, общие виджеты, гостевые запросы, TON и Stars. [Аудит 10.5](https://github.com/Telorite/telorite/blob/next/docs/bot-api-10.5/README.md) фиксирует покрытие и расхождения. |
| **Dispatcher и dptree** | Переход на `telorite-dptree` 0.6.0 с прежним Rust-импортом `dptree`. Проверяемая конфигурация Dispatcher и polling, опциональные типизированные фильтры ответов и очистка команд, явная подписка на обновления в Axum. Исправлены offset polling, отмена и остановка. |
| **Отправка** | Опциональные планировщик, Outbox и Drafter для текстовых и Rich-черновиков. Уже принятый черновик без доступного ID не редактируется и не отправляется повторно автоматически. Multipart-вложения получают разные имена частей; неоднозначная ошибка API не разрешает повтор запроса. |
| **Хранение состояния** | Диалоговые бэкенды в `telorite-storage`, атомарная инициализация включается отдельно. Storage V2: области ключей, условные записи по версии, транзакции и аренды с fencing. Есть InMem, SQLite, PostgreSQL и опциональный Turso; Redis доступен для диалогов. Перед миграцией проверь путь SQLite и версию сохранённого бинарного состояния. |
| **Текст и ссылки** | Проверяемые смещения UTF-16, разбор сущностей, исправления HTML/MarkdownV2 и Rich-рендеринга. `telorite-url` разбирает, строит и извлекает ссылки Telegram. Неизвестные сущности можно хранить в архиве, но нельзя отправлять типизированным запросом. |
| **Совместимость и исправления** | Ответы сохраняются в типах Invoice и Dice; незнакомые теги обновлений и опросов можно архивировать. Уточнены дискриминаторы Passport, денежные суммы, медиа и поля файлов. Перечень исправлений 0.21.0 есть в changelog. |
| **Даты и интервалы** | Публичные даты Bot API и сроки модерации переведены на Jiff 1. Секунды Unix и нулевые значения на проводе сохраняются; при ручном создании дат или хранении сырых типов Chrono см. гайд миграции. |
| **Пакеты и платформы** | Основной пакет `telorite`, вспомогательные `telorite-*`. Нужен Rust 1.94 или новее. Linux — Tier 1, macOS, Windows, FreeBSD и WASM — Tier 2. В Workerd проверяются отдельные сценарии, а не полный паритет. Статистика экспериментальная. |

[Полный changelog](https://github.com/Telorite/telorite/blob/next/CHANGELOG.md) · [Changelog ядра](https://github.com/Telorite/telorite/blob/next/crates/teloxide-core/CHANGELOG.md) · [Гайд миграции](https://github.com/Telorite/telorite/blob/next/MIGRATION_GUIDE.md)

## Быстрый старт

Создай бота через [@BotFather](https://t.me/BotFather) и проект через
`cargo new my_bot`. Понадобится Rust **1.94 или новее**. Добавь зависимости:

```toml
[dependencies]
telorite = { version = "0.21.0" }
tokio = { version = "1.39", features = ["macros", "rt-multi-thread"] }
```

Сохрани этот код в `src/main.rs`. Напиши боту, и он отправит кубик в тот же чат.

```rust,no_run
use telorite::prelude::*;

#[tokio::main]
async fn main() {
    telorite::repl(Bot::from_env(), |bot: Bot, msg: Message| async move {
        bot.send_dice(msg.chat.id).await?;
        Ok(())
    })
    .await;
}
```

Задай `TELOXIDE_TOKEN` в окружении и запусти `cargo run`. Не добавляй токен
в Git. В [руководстве](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md#getting-started) есть команды настройки для Linux,
macOS и Windows.

Устанавливается `telorite` с crates.io. Пакет `teloxide` относится к исходному
проекту. Сохраняй `Cargo.lock` для воспроизводимой сборки.

## Что можно собрать

- **Telegram Bot API 10.5.** Типизированные запросы и обновления. Поддержанные возможности и расхождения описаны в [аудите API](https://github.com/Telorite/telorite/blob/next/docs/bot-api-10.5/README.md).
- **Маршрутизация обновлений.** Long polling или webhooks, обработчики на [dptree](https://github.com/Telorite/telorite/blob/next/DPTREE_GUIDE.md) и [типизированные команды](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md#commands) с feature `macros`.
- **Управляемая очередь отправки.** [`OutboundQueue`](https://github.com/Telorite/telorite/blob/next/docs/OUTBOUND_SCHEDULER.md) позволяет делить лимиты между отправителями. Обычные запросы `Bot` не используют её автоматически.
- **Форматирование и черновики.** [Обработка HTML и Markdown](https://github.com/Telorite/telorite/blob/next/docs/RICH_TEXT.md) и [асинхронная отправка черновиков](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md#optional-runtime-features) включаются отдельно.

### Состояние и диалоги

[Хранилище диалогов](https://github.com/Telorite/telorite/blob/next/docs/BOT_GUIDE.md#dialogues-management) сохраняет состояние
разговора между обновлениями. [Storage V2](https://github.com/Telorite/telorite/tree/next/crates/teloxide-storage)
предоставляет отдельный KV API с пространствами ключей, условной записью
и арендами. [Крейт статистики](https://github.com/Telorite/telorite/tree/next/crates/teloxide-statistics)
в линейке 0.21 остаётся экспериментальным.

## Платформы и релизы

**Linux — Tier 1.** macOS, Windows, FreeBSD и WASM — Tier 2, с
[отдельными проверками перед релизом](https://github.com/Telorite/telorite/blob/next/docs/development/release.md#required-release-platform-checks).
[Эксперимент Workers](https://github.com/Telorite/telorite/tree/next/experiments/cloudflare-tokio)
проверяет отдельные сценарии в Workerd. У обычного WASM свой набор проверок;
ни тот, ни другой не подтверждают полный паритет с нативным Dispatcher.

[Релизы](https://github.com/Telorite/telorite/releases) · [Миграция](https://github.com/Telorite/telorite/blob/next/MIGRATION_GUIDE.md) · [Имена пакетов и алиасы](https://github.com/Telorite/telorite/blob/next/docs/releases/telorite-packaging.md)

## Сообщество

В основе Telorite — работа проекта [Teloxide](https://github.com/teloxide/teloxide)
и его контрибьюторов. Принимаем вклады на русском и английском.

[Как внести вклад](https://github.com/Telorite/telorite/blob/next/CONTRIBUTING.ru.md) · [Поддержка](https://github.com/Telorite/telorite/blob/next/SUPPORT.ru.md) · [Безопасность](https://github.com/Telorite/telorite/security/policy) · [MIT](https://github.com/Telorite/telorite/blob/next/LICENSE)
