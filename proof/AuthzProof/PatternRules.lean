module
public import AuthzProof.OptionRules
public import AuthzProof.CatalogRegisterResources
public import AuthzProof.Service

/-! Which resource patterns and resource options a schema may declare (§4.2, rules 5 to 7). -/

@[expose] public section
open Aeneas.Bounded authz
open AuthzProof.CatalogRegisterResources (TokenBytes VariableMeaning)

namespace AuthzProof.SchemaRules
open Gives

abbrev Pattern := domain.Pattern
abbrev Atom := domain.Atom
abbrev Resource := descriptor.Resource

/-- The parts of a text between slashes. -/
def Parts (t : Text) (K : List Text → Ans β → Prop) (o : Ans β) : Prop :=
  ∃ parts : List Text, parts.map (·.val) = t.val.splitOn ⟨47, by decide⟩ ∧ K parts o

/-- The machine number `n`. -/
def Sized (n : Nat) (K : Std.Usize → Ans β → Prop) (o : Ans β) : Prop := ∃ u : Std.Usize, u.val = n ∧ K u o

/-- Literals and variables take turns, starting with a literal. No variable repeats, there are at most 256
parts, and the shortest name that fits has at most 65,536 bytes. The state is the parts so far with that length. -/
def PatternPart (s : Vec Atom × Std.Usize) (part : Text) : Ans (Vec Atom × Std.Usize) → Prop :=
  let before := s.2.val + if s.1.val.length = 0 then 0 else 1
  Pick (s.1.val.length = 256) (Refuse .InvalidPattern) <|
  Pick (s.1.val.length % 2 = 0)
    (Pick (TokenBytes part.val)
      (Pick (65536 < before + part.val.length) (Refuse .InvalidPattern)
        (Adds s.1 (.Literal part) fun atoms => Sized (before + part.val.length) fun n => Ok (atoms, n)))
      (Refuse .InvalidPattern))
    (Then (VariableMeaning part) fun id =>
      Pick (.Id id ∈ s.1.val) (Refuse .InvalidPattern) <|
      Pick (65536 < before + 1) (Refuse .InvalidPattern) <|
      Adds s.1 (.Id id) fun atoms => Sized (before + 1) fun n => Ok (atoms, n))

def PatternDecl (t : Text) : Ans Pattern → Prop :=
  Parts t fun parts => Goes PatternPart (fun s => Ok ⟨s.1⟩) (alloc.vec.Vec.new _, ⟨0, by decide⟩) parts

/-- Some name could match both, or name a singleton in one and a collection in the other. -/
def Conflict (p q : Pattern) : Prop :=
  let common := min p.atoms.val.length q.atoms.val.length
  (p.atoms.val.length = q.atoms.val.length ∨ common % 2 = 1) ∧
  ∀ i < common, ∀ x y, p.atoms.val[i]? = some (.Literal x) → q.atoms.val[i]? = some (.Literal y) → x = y

/-- A pattern beside those already there. -/
def Apart (ps : List Pattern) (p : Pattern) : Ans Unit → Prop :=
  Pick (∃ q ∈ ps, Conflict q p) (Refuse .ConflictingPatterns) (Ok ())

def ApartAll (ps qs : List Pattern) : Ans Unit → Prop :=
  Pick (∃ p ∈ qs, ∃ q ∈ ps, Conflict q p) (Refuse .ConflictingPatterns) (Ok ())

/-- The word `service`, which no collection may take. -/
def serviceWord : List Std.U8 :=
  [⟨115, by decide⟩, ⟨101, by decide⟩, ⟨114, by decide⟩, ⟨118, by decide⟩, ⟨105, by decide⟩, ⟨99, by decide⟩, ⟨101, by decide⟩]
/-- The word `name`. -/
def nameWord : Text := (Str.ofBytes [110, 97, 109, 101]).bytes

def PluralOK (t : Text) : Prop := AuthzProof.Authoring.LowerCamel t ∧ t.val ≠ serviceWord

def PatternNext (ps : Vec Pattern) (t : Text) : Ans (Vec Pattern) → Prop :=
  Then (PatternDecl t) fun p => Then (Apart ps.val p) fun _ => Adds ps p Ok

/-- A `google.api.resource` option on a message. `required` says whether it has to give a plural. -/
def ResourceDecl (message : Text) (option : Record) (required : Bool) : Ans Resource → Prop :=
  Then (Record.StringMeaning option (tag 1)) fun type =>
  Parts type fun parts => match parts with
    | [api, noun] =>
      Pick (AuthzProof.Service.Dns api ∧ Ceiling.Title noun.val)
        (Then (Record.StringMeaning option (tag 5)) fun plural =>
          Pick (PluralOK plural ∨ required = false ∧ plural.val = [])
            (Then (Record.StringMeaning option (tag 3)) fun field =>
              Pick ((Record.occurrences option.fields.val (tag 2)).length = 0) (Refuse .InvalidPattern) <|
              Pick (64 < (Record.occurrences option.fields.val (tag 2)).length) (Refuse .TooManyPatterns) <|
              Then (Record.StringsMeaning option (tag 2)) fun texts =>
              Goes PatternNext (fun ps => Ok
                { message
                  service := api
                  noun
                  name_field := if field.val = [] then nameWord else field
                  resource_type := type
                  plural
                  patterns := ps }) (alloc.vec.Vec.new _) texts.val)
            (Refuse .ConflictingPlural))
        (Refuse .InvalidResource)
    | _ => Refuse .InvalidResource

/-- A resource beside those already there: another type, another plural and other names. -/
def DistinctFrom (r : Resource) (rs : List Resource) : Ans Unit → Prop :=
  Goes (fun (_ : Unit) other =>
      Pick (r.resource_type = other.resource_type) (Refuse .InvalidResource) <|
      Pick (r.plural = other.plural) (Refuse .ConflictingPlural) <|
      ApartAll other.patterns.val r.patterns.val) Ok () rs

end AuthzProof.SchemaRules
