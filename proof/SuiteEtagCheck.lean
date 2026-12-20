import Suite

/-! Check the complete quoted tag as well as four projections. Its literal
    segments follow the v1 length-prefixed grammar, in declaration order.
    None of the fixture strings require a percent escape. -/
open Aeneas.Bounded authz
namespace Suite
set_option Elab.async false
set_option maxRecDepth 200000
set_option maxHeartbeats 1500000000
set_option pp.structureInstances false
set_option pp.deepTerms true
set_option pp.maxSteps 2000000

def fds : Slice Std.U8 := ⟨suiteDescriptors, by decide +kernel⟩
def catalog := descriptor.register.Catalog.interpret fds (utf8% "suite.v1.WidgetService")

def tagged : Result (core.result.Result name.Text descriptor.RegistrationError) := do
  match ← catalog with
  | .Err e => return .Err e
  | .Ok c => return .Ok (← descriptor.Catalog.etag c)

def observed : Result (core.result.Result (name.Text × Nat × List Nat × List Nat × List Nat)
    descriptor.RegistrationError) := do
  match ← tagged with
  | .Err e => return .Err e
  | .Ok tag =>
    let bytes := tag.val.map (·.val)
    return .Ok (tag, bytes.length, bytes.take 4, (bytes.drop 185).take 4, (bytes.drop 2235).take 3)

open Lean Elab Term in
elab "literalBytes%[" chunks:str,* "]" : term => do
  let bytes := (String.join (chunks.getElems.toList.map (·.getString))).toUTF8
  let byte := mkApp (mkConst ``UScalar.wrap) (mkConst ``UScalarTy.U8)
  Meta.mkListLit (mkConst ``Std.U8) (bytes.data.toList.map fun b => mkApp byte (mkNatLit b.toNat))

def expectedTag : name.Text := ⟨literalBytes%[
  "\"v1S15:widgets.example;R1[22:widgets.example/Widget;7:widgets;15:suite.v1.Widget;15:widgets.example;6:Widget;4:name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]]",
  "K14[",
  "11:widgets.get;22:widgets.example/Widget;3:get;r01[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "12:widgets.list;22:widgets.example/Widget;4:list;r01[4(L9:companies;V7:company;L5:teams;V4:team;)]",
  "14:widgets.create;22:widgets.example/Widget;6:create;c01[4(L9:companies;V7:company;L5:teams;V4:team;)]",
  "22:widgets.setDisplayName;22:widgets.example/Widget;14:setDisplayName;u02[4(L9:companies;V7:company;L5:teams;V4:team;)6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "18:widgets.setSummary;22:widgets.example/Widget;10:setSummary;u02[4(L9:companies;V7:company;L5:teams;V4:team;)6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "16:widgets.setOwner;22:widgets.example/Widget;8:setOwner;a02[4(L9:companies;V7:company;L5:teams;V4:team;)6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "20:widgets.setItemOwner;22:widgets.example/Widget;12:setItemOwner;a02[4(L9:companies;V7:company;L5:teams;V4:team;)6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "20:widgets.setItemLabel;22:widgets.example/Widget;12:setItemLabel;u02[4(L9:companies;V7:company;L5:teams;V4:team;)6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "19:widgets.setReviewer;22:widgets.example/Widget;11:setReviewer;u02[4(L9:companies;V7:company;L5:teams;V4:team;)6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "22:widgets.setReaderOwner;22:widgets.example/Widget;14:setReaderOwner;a02[4(L9:companies;V7:company;L5:teams;V4:team;)6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "14:widgets.update;22:widgets.example/Widget;6:update;u01[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "15:widgets.inspect;22:widgets.example/Widget;7:inspect;r01[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "15:widgets.compare;22:widgets.example/Widget;7:compare;r01[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]",
  "14:widgets.search;22:widgets.example/Widget;6:search;r01[4(L9:companies;V7:company;L5:teams;V4:team;)]",
  "]M8[",
  "32:suite.v1.WidgetService/GetWidget;25:suite.v1.GetWidgetRequest;QRU1[11:widgets.get;22:widgets.example/Widget;3:get;r0X4:name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()-]--Ag22:widgets.example/Widget;X4:name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()-",
  "34:suite.v1.WidgetService/ListWidgets;27:suite.v1.ListWidgetsRequest;QRU1[12:widgets.list;22:widgets.example/Widget;4:list;r0P6:parent;1[4(L9:companies;V7:company;L5:teams;V4:team;)]01(4:team;)-]--Al22:widgets.example/Widget;P6:parent;1[4(L9:companies;V7:company;L5:teams;V4:team;)]01(4:team;)-",
  "35:suite.v1.WidgetService/CreateWidget;28:suite.v1.CreateWidgetRequest;QWU1[14:widgets.create;22:widgets.example/Widget;6:create;c0P6:parent;1[4(L9:companies;V7:company;L5:teams;V4:team;)]00()-]--Ac22:widgets.example/Widget;P6:parent;1[4(L9:companies;V7:company;L5:teams;V4:team;)]00()C06:widget;P6:parent;1[4(L9:companies;V7:company;L5:teams;V4:team;)]00()",
  "69{4:name;1ws0-12:display_name;1ws0g22:widgets.setDisplayName;22:widgets.example/Widget;14:setDisplayName;u0",
  "7:summary;1ws0g18:widgets.setSummary;22:widgets.example/Widget;10:setSummary;u04:slot;1ws19:placement;-5:owner;1ws19:placement;g16:widgets.setOwner;22:widgets.example/Widget;8:setOwner;a0",
  "5:items;cwm1;0-11:create_time;1os0-8:metadata;1wm2;0-6:policy;1wm3;0-}",
  "2{5:owner;1ws0g20:widgets.setItemOwner;22:widgets.example/Widget;12:setItemOwner;a05:label;1ws0g20:widgets.setItemLabel;22:widgets.example/Widget;12:setItemLabel;u0}",
  "1{12:review_owner;1ws0g19:widgets.setReviewer;22:widgets.example/Widget;11:setReviewer;u0}2{6:reader;1wm4;16:access;-6:writer;1wm5;16:access;-}",
  "1{5:owner;1ws0g22:widgets.setReaderOwner;22:widgets.example/Widget;14:setReaderOwner;a0}1{5:label;1ws0-}",
  "35:suite.v1.WidgetService/UpdateWidget;28:suite.v1.UpdateWidgetRequest;QWU2[14:widgets.update;22:widgets.example/Widget;6:update;u0X11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()-14:widgets.create;22:widgets.example/Widget;6:create;c0Q11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()C13:allow_missing;]--Au22:widgets.example/Widget;X11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()U16:widget;X11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()",
  "69{4:name;1ws0-12:display_name;1ws0g22:widgets.setDisplayName;22:widgets.example/Widget;14:setDisplayName;u0",
  "7:summary;1ws0g18:widgets.setSummary;22:widgets.example/Widget;10:setSummary;u04:slot;1ws19:placement;-5:owner;1ws19:placement;g16:widgets.setOwner;22:widgets.example/Widget;8:setOwner;a0",
  "5:items;cwm1;0-11:create_time;1os0-8:metadata;1wm2;0-6:policy;1wm3;0-}",
  "2{5:owner;1ws0g20:widgets.setItemOwner;22:widgets.example/Widget;12:setItemOwner;a05:label;1ws0g20:widgets.setItemLabel;22:widgets.example/Widget;12:setItemLabel;u0}",
  "1{12:review_owner;1ws0g19:widgets.setReviewer;22:widgets.example/Widget;11:setReviewer;u0}2{6:reader;1wm4;16:access;-6:writer;1wm5;16:access;-}",
  "1{5:owner;1ws0g22:widgets.setReaderOwner;22:widgets.example/Widget;14:setReaderOwner;a0}1{5:label;1ws0-}",
  "36:suite.v1.WidgetService/InspectWidget;29:suite.v1.InspectWidgetRequest;QRU2[15:widgets.inspect;22:widgets.example/Widget;7:inspect;r0X11:widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()-15:widgets.compare;22:widgets.example/Widget;7:compare;r0X5:other;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]00()-]----",
  "36:suite.v1.WidgetService/SearchWidgets;29:suite.v1.SearchWidgetsRequest;QRU1[14:widgets.search;22:widgets.example/Widget;6:search;r0P6:parent;1[4(L9:companies;V7:company;L5:teams;V4:team;)]00()-]F11:widgets.get;22:widgets.example/Widget;3:get;r0---",
  "38:suite.v1.WidgetService/BatchGetWidgets;31:suite.v1.BatchGetWidgetsRequest;QRU1[11:widgets.get;22:widgets.example/Widget;3:get;r0X15:requests[].name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]10()-]-B8:requests;-0()N-AG22:widgets.example/Widget;X15:requests[].name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]10()-",
  "41:suite.v1.WidgetService/BatchUpdateWidgets;34:suite.v1.BatchUpdateWidgetsRequest;QWU2[14:widgets.update;22:widgets.example/Widget;6:update;u0X22:requests[].widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]10()-14:widgets.create;22:widgets.example/Widget;6:create;c0Q22:requests[].widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]10()C24:requests[].allow_missing;]-B8:requests;-2(11:update_mask;13:allow_missing;)N-AU22:widgets.example/Widget;X22:requests[].widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]10()U117:requests[].widget;X22:requests[].widget.name;1[6(L9:companies;V7:company;L5:teams;V4:team;L7:widgets;V6:widget;)]10()",
  "69{4:name;1ws0-12:display_name;1ws0g22:widgets.setDisplayName;22:widgets.example/Widget;14:setDisplayName;u0",
  "7:summary;1ws0g18:widgets.setSummary;22:widgets.example/Widget;10:setSummary;u04:slot;1ws19:placement;-5:owner;1ws19:placement;g16:widgets.setOwner;22:widgets.example/Widget;8:setOwner;a0",
  "5:items;cwm1;0-11:create_time;1os0-8:metadata;1wm2;0-6:policy;1wm3;0-}",
  "2{5:owner;1ws0g20:widgets.setItemOwner;22:widgets.example/Widget;12:setItemOwner;a05:label;1ws0g20:widgets.setItemLabel;22:widgets.example/Widget;12:setItemLabel;u0}",
  "1{12:review_owner;1ws0g19:widgets.setReviewer;22:widgets.example/Widget;11:setReviewer;u0}2{6:reader;1wm4;16:access;-6:writer;1wm5;16:access;-}",
  "1{5:owner;1ws0g22:widgets.setReaderOwner;22:widgets.example/Widget;14:setReaderOwner;a0}1{5:label;1ws0-}",
  "]\""], by decide +kernel⟩

-- Opening quote and v1S, K14[ after the resource, M8[ after the keys.
kernel_reduction quoted : observed =
  .ok (.Ok (expectedTag, 7842, [34, 118, 49, 83], [75, 49, 52, 91], [77, 56, 91]))

#print axioms quoted
run_cmd Lean.Elab.Command.liftTermElabM (AuthzProof.inspectComputations #[``observed, ``expectedTag])
#reduce observed
end Suite
