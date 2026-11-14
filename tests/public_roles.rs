// Copyright (c) 2026 Contributors to the Eclipse Foundation
// SPDX-License-Identifier: Apache-2.0
//! Compile the actual service call shapes; no middleware is replaced by a mock.
#![forbid(unsafe_code)]
#![allow(dead_code, missing_docs)]

mod common;
use common::Telemetry;
use up_rust_core::communication::{
    two_mode::{Publisher, PublisherSetup, Subscriber, SubscriberSetup},
    LocalUriProvider,
};
use up_rust_core::transport::{Received, SendError, SendReport, StartupError, TransportSetup};
use up_wire_native::{BorrowError, InPlace, NativeAgreement, NativeWire};

fn prepare_publisher(
    setup: &TransportSetup,
    uri: &dyn LocalUriProvider,
    agreement: &'static NativeAgreement,
) -> Result<PublisherSetup<Telemetry, InPlace>, StartupError> {
    Publisher::<Telemetry>::on(setup, uri, 0x8001)
        .wire(NativeWire::new(agreement))
        .build()
}

fn prepare_subscriber(
    setup: &TransportSetup,
    topic: up_rust_core::uri::UUri,
    agreement: &'static NativeAgreement,
) -> Result<SubscriberSetup<Telemetry, InPlace>, StartupError> {
    Subscriber::<Telemetry>::on(setup, topic)
        .wire(NativeWire::new(agreement))
        .build()
}

fn publish(
    publisher: &Publisher<Telemetry, InPlace>,
    sequence: u32,
) -> Result<SendReport, SendError> {
    publisher.publish_in_place(|loan| {
        loan.into_initializer()
            .sequence(sequence)
            .temperature_milli_c(-12_500)
            .status(2)
            .reserved_fill_with(|_| 0)
            .finish()
    })
}

fn borrow(received: &Received<Telemetry, InPlace>) -> Result<&Telemetry, BorrowError> {
    // The returned reference cannot outlive the retained receive owner.
    received.payload()
}
