import Suite.Schema

/-! Independent §4.2–4.5 expectations for tests/fixtures/suite.proto. The
    public catalog also retains the schema used by the request binder. -/
open Aeneas.Bounded authz descriptor
namespace Suite
set_option maxRecDepth 10000

def widgetType := t%"widgets.example/Widget"
def parent : domain.Pattern :=
  ⟨⟨[.Literal t%"companies", .Id t%"company", .Literal t%"teams", .Id t%"team"], by decide⟩⟩
def widget : domain.Pattern :=
  ⟨⟨[.Literal t%"companies", .Id t%"company", .Literal t%"teams", .Id t%"team",
     .Literal t%"widgets", .Id t%"widget"], by decide⟩⟩
def parents : Slice domain.Pattern := ⟨[parent], by decide⟩
def widgets : Slice domain.Pattern := ⟨[widget], by decide⟩
def both : Slice domain.Pattern := ⟨[parent, widget], by decide⟩
def resource : Resource :=
  ⟨t%"suite.v1.Widget", t%"widgets.example", t%"Widget", t%"name", widgetType, t%"widgets", widgets⟩

def getKey : Permission := ⟨t%"widgets.get", widgetType, t%"get", .Read, false⟩
def listKey : Permission := ⟨t%"widgets.list", widgetType, t%"list", .Read, false⟩
def createKey : Permission := ⟨t%"widgets.create", widgetType, t%"create", .Create, false⟩
def updateKey : Permission := ⟨t%"widgets.update", widgetType, t%"update", .Update, false⟩
def inspectKey : Permission := ⟨t%"widgets.inspect", widgetType, t%"inspect", .Read, false⟩
def compareKey : Permission := ⟨t%"widgets.compare", widgetType, t%"compare", .Read, false⟩
def searchKey : Permission := ⟨t%"widgets.search", widgetType, t%"search", .Read, false⟩
def display : Permission := ⟨t%"widgets.setDisplayName", widgetType, t%"setDisplayName", .Update, false⟩
def summary : Permission := ⟨t%"widgets.setSummary", widgetType, t%"setSummary", .Update, false⟩
def owner : Permission := ⟨t%"widgets.setOwner", widgetType, t%"setOwner", .Admin, false⟩
def itemOwner : Permission := ⟨t%"widgets.setItemOwner", widgetType, t%"setItemOwner", .Admin, false⟩
def itemLabel : Permission := ⟨t%"widgets.setItemLabel", widgetType, t%"setItemLabel", .Update, false⟩
def reviewer : Permission := ⟨t%"widgets.setReviewer", widgetType, t%"setReviewer", .Update, false⟩
def readerOwner : Permission := ⟨t%"widgets.setReaderOwner", widgetType, t%"setReaderOwner", .Admin, false⟩

-- Create and upsert check guards on the parent. Update checks them on the widget.
def keys : Slice Key := ⟨[
  ⟨getKey, widgets⟩, ⟨listKey, parents⟩, ⟨createKey, parents⟩,
  ⟨display, both⟩, ⟨summary, both⟩, ⟨owner, both⟩, ⟨itemOwner, both⟩,
  ⟨itemLabel, both⟩, ⟨reviewer, both⟩, ⟨readerOwner, both⟩,
  ⟨updateKey, widgets⟩, ⟨inspectKey, widgets⟩, ⟨compareKey, widgets⟩, ⟨searchKey, parents⟩], by decide⟩

-- Index 0 is Widget. A map leads to its value, and create_time is output-only.
def shape : descriptor.Shape := ⟨⟨[
  ⟨[⟨t%"name", none, false, true, none, none⟩,
    ⟨t%"display_name", none, false, false, none, some display⟩,
    ⟨t%"summary", none, false, false, none, some summary⟩,
    ⟨t%"slot", none, false, false, some t%"placement", none⟩,
    ⟨t%"owner", none, false, false, some t%"placement", some owner⟩,
    ⟨t%"items", some ⟨1, by decide⟩, true, false, none, none⟩,
    ⟨t%"create_time", none, false, true, none, none⟩,
    ⟨t%"metadata", some ⟨2, by decide⟩, false, false, none, none⟩,
    ⟨t%"policy", some ⟨3, by decide⟩, false, false, none, none⟩], by decide⟩,
  ⟨[⟨t%"owner", none, false, false, none, some itemOwner⟩,
    ⟨t%"label", none, false, false, none, some itemLabel⟩], by decide⟩,
  ⟨[⟨t%"review_owner", none, false, false, none, some reviewer⟩], by decide⟩,
  ⟨[⟨t%"reader", some ⟨4, by decide⟩, false, false, some t%"access", none⟩,
    ⟨t%"writer", some ⟨5, by decide⟩, false, false, some t%"access", none⟩], by decide⟩,
  ⟨[⟨t%"owner", none, false, false, none, some readerOwner⟩], by decide⟩,
  ⟨[⟨t%"label", none, false, false, none, none⟩], by decide⟩], by decide⟩⟩

def noVars : Slice Str := ⟨[], by decide⟩
def byName : Binding := ⟨.Resource t%"name", widgets, false, noVars⟩
def byTeam : Binding := ⟨.Parent t%"parent", parents, false, ⟨[t%"team"], by decide⟩⟩
def byParent : Binding := ⟨.Parent t%"parent", parents, false, noVars⟩
def byBody : Binding := ⟨.Resource t%"widget.name", widgets, false, noVars⟩
def eachName : Binding := ⟨.Resource t%"requests[].name", widgets, true, noVars⟩
def eachBody : Binding := ⟨.Resource t%"requests[].widget.name", widgets, true, noVars⟩

def methods : Slice Method := ⟨[
  ⟨t%"suite.v1.WidgetService/GetWidget", t%"suite.v1.GetWidgetRequest", .Requirements, .ReadOnly,
   ⟨[⟨getKey, byName, none⟩], by decide⟩, some ⟨.Get, widgetType, byName⟩, none, none, false, none⟩,
  ⟨t%"suite.v1.WidgetService/ListWidgets", t%"suite.v1.ListWidgetsRequest", .Requirements, .ReadOnly,
   ⟨[⟨listKey, byTeam, none⟩], by decide⟩, some ⟨.List, widgetType, byTeam⟩, none, none, false, none⟩,
  ⟨t%"suite.v1.WidgetService/CreateWidget", t%"suite.v1.CreateWidgetRequest", .Requirements, .Mutating,
   ⟨[⟨createKey, byParent, none⟩], by decide⟩, some ⟨.Create, widgetType, byParent⟩, none, none, false,
   some ⟨.Create, t%"widget", byParent, shape, false⟩⟩,
  ⟨t%"suite.v1.WidgetService/UpdateWidget", t%"suite.v1.UpdateWidgetRequest", .Requirements, .Mutating,
   ⟨[⟨updateKey, byBody, none⟩, ⟨createKey, ⟨.ParentOf t%"widget.name", widgets, false, noVars⟩,
     some t%"allow_missing"⟩], by decide⟩, some ⟨.Update, widgetType, byBody⟩, none, none, false,
   some ⟨.Update, t%"widget", byBody, shape, true⟩⟩,
  ⟨t%"suite.v1.WidgetService/InspectWidget", t%"suite.v1.InspectWidgetRequest", .Requirements, .ReadOnly,
   ⟨[⟨inspectKey, byBody, none⟩, ⟨compareKey, ⟨.Resource t%"other", widgets, false, noVars⟩, none⟩],
     by decide⟩, none, none, none, false, none⟩,
  ⟨t%"suite.v1.WidgetService/SearchWidgets", t%"suite.v1.SearchWidgetsRequest", .Requirements, .ReadOnly,
   ⟨[⟨searchKey, byParent, none⟩], by decide⟩, none, none, some getKey, false, none⟩,
  ⟨t%"suite.v1.WidgetService/BatchGetWidgets", t%"suite.v1.BatchGetWidgetsRequest", .Requirements, .ReadOnly,
   ⟨[⟨getKey, eachName, none⟩], by decide⟩, some ⟨.BatchGet, widgetType, eachName⟩,
   some ⟨t%"requests", none, noVars, .Never, none, t%""⟩, none, false, none⟩,
  ⟨t%"suite.v1.WidgetService/BatchUpdateWidgets", t%"suite.v1.BatchUpdateWidgetsRequest", .Requirements, .Mutating,
   ⟨[⟨updateKey, eachBody, none⟩, ⟨createKey, ⟨.ParentOf t%"requests[].widget.name", widgets, true, noVars⟩,
     some t%"requests[].allow_missing"⟩], by decide⟩, some ⟨.BatchUpdate, widgetType, eachBody⟩,
   some ⟨t%"requests", none, ⟨[t%"update_mask", t%"allow_missing"], by decide⟩, .Never, none, t%""⟩, none, false,
   some ⟨.Update, t%"requests[].widget", eachBody, shape, true⟩⟩], by decide⟩

def expected : Catalog := ⟨t%"suite.v1.WidgetService", some t%"widgets.example", ⟨[resource], by decide⟩, methods, keys, schema⟩
end Suite
