module

public import Sqlemma.Core.Plan

/-!
# Decidable syntactic equality on the IR

Provides `DecidableEq` for contexts, variables, sort keys, aggregates, and the
mutual IR family `Expr`, `Exprs`, `Plan`, `Rows` and `Query` (`SPEC.md` §8.1, §8.3).

For the mutual family, we define structural Boolean equality (`beq`) together with
soundness (`eq_of_beq`) and reflexivity (`beq_refl`), and derive `DecidableEq`
from them. No casts or heterogeneous equality appear in any public statement.
-/

@[expose] public section

namespace Sqlemma

variable {D : Dialect}

/-! ## Contexts and variables -/

instance : DecidableEq (Binding D)
  | .row s₁, .row s₂ =>
    if h : s₁ = s₂ then isTrue (h ▸ rfl)
    else isFalse fun heq => h (by cases heq; rfl)
  | .rel s₁, .rel s₂ =>
    if h : s₁ = s₂ then isTrue (h ▸ rfl)
    else isFalse fun heq => h (by cases heq; rfl)
  | .row _, .rel _ => isFalse nofun
  | .rel _, .row _ => isFalse nofun

/-- `Col.sameAs` is reflexive. -/
theorem Col.sameAs_refl : {s : Schema D} → {t : D.Ty} → (c : Col s t) →
    c.sameAs c = true
  | _, _, .here => rfl
  | _, _, .there c => Col.sameAs_refl c

instance {s : Schema D} {t : D.Ty} : DecidableEq (Col s t) := fun c₁ c₂ =>
  if h : c₁.sameAs c₂ = true then
    isTrue (Col.eq_of_sameAs c₁ c₂ h)
  else
    isFalse fun heq => h (heq ▸ Col.sameAs_refl c₁)

def Cols.decEq {s : Schema D} : {ts : Schema D} → DecidableEq (Cols s ts)
  | [], .nil, .nil => isTrue rfl
  | _ :: _, .cons c₁ cs₁, .cons c₂ cs₂ =>
    if hc : c₁ = c₂ then
      match Cols.decEq cs₁ cs₂ with
      | isTrue hcs => isTrue (hc ▸ hcs ▸ rfl)
      | isFalse hcs => isFalse fun h => by cases h; exact hcs rfl
    else isFalse fun h => by cases h; exact hc rfl

instance {s ts : Schema D} : DecidableEq (Cols s ts) := Cols.decEq

def Var.decEq : {Γ : Ctx D} → {t : D.Ty} → DecidableEq (Var Γ t)
  | .row _ :: _, _, .here c₁, .here c₂ =>
    if h : c₁ = c₂ then isTrue (h ▸ rfl)
    else isFalse fun heq => by cases heq; exact h rfl
  | _ :: _, _, .there v₁, .there v₂ =>
    match Var.decEq v₁ v₂ with
    | isTrue hv => isTrue (hv ▸ rfl)
    | isFalse hv => isFalse fun heq => by cases heq; exact hv rfl
  | .row _ :: _, _, .here _, .there _ => isFalse nofun
  | .row _ :: _, _, .there _, .here _ => isFalse nofun

instance {Γ : Ctx D} {t : D.Ty} : DecidableEq (Var Γ t) := Var.decEq

def RelVar.decEq : {Γ : Ctx D} → {s : Schema D} → DecidableEq (RelVar Γ s)
  | .rel _ :: _, _, .here, .here => isTrue rfl
  | _ :: _, _, .there v₁, .there v₂ =>
    match RelVar.decEq v₁ v₂ with
    | isTrue hv => isTrue (hv ▸ rfl)
    | isFalse hv => isFalse fun heq => by cases heq; exact hv rfl
  | .rel _ :: _, _, .here, .there _ => isFalse nofun
  | .rel _ :: _, _, .there _, .here => isFalse nofun

instance {Γ : Ctx D} {s : Schema D} : DecidableEq (RelVar Γ s) := RelVar.decEq

/-! ## Sort keys and aggregates -/

instance {s : Schema D} : DecidableEq (SortKey s) := fun k₁ k₂ => by
  cases k₁ with | mk t₁ c₁ d₁ n₁ =>
  cases k₂ with | mk t₂ c₂ d₂ n₂ =>
  if ht : t₁ = t₂ then
    subst ht
    if hc : c₁ = c₂ then
      if hd : d₁ = d₂ then
        if hn : n₁ = n₂ then
          exact isTrue (by subst hc; subst hd; subst hn; rfl)
        else exact isFalse fun h => hn (by cases h; rfl)
      else exact isFalse fun h => hd (by cases h; rfl)
    else exact isFalse fun h => hc (by cases h; rfl)
  else exact isFalse fun h => ht (by cases h; rfl)

instance {s ks : Schema D} : DecidableEq (Group s ks) := fun g₁ g₂ =>
  match g₁, g₂ with
  | .scalar, .scalar => isTrue rfl
  | .keys cs₁, .keys cs₂ =>
    if h : cs₁ = cs₂ then isTrue (h ▸ rfl)
    else isFalse fun heq => by cases heq; exact h rfl
  | .scalar, .keys _ => isFalse nofun
  | .keys _, .scalar => isFalse nofun

instance {s : Schema D} {r : D.Ty} : DecidableEq (AggCall D s r) := fun a₁ a₂ => by
  cases a₁ with | mk args₁ op₁ cols₁ dist₁ flt₁ ord₁ =>
  cases a₂ with | mk args₂ op₂ cols₂ dist₂ flt₂ ord₂ =>
  if ha : args₁ = args₂ then
    subst ha
    if hop : op₁ = op₂ then
      if hc : cols₁ = cols₂ then
        if hd : dist₁ = dist₂ then
          if hf : flt₁ = flt₂ then
            if ho : ord₁ = ord₂ then
              exact isTrue (by subst hop; subst hc; subst hd; subst hf; subst ho; rfl)
            else exact isFalse fun h => ho (by cases h; rfl)
          else exact isFalse fun h => hf (by cases h; rfl)
        else exact isFalse fun h => hd (by cases h; rfl)
      else exact isFalse fun h => hc (by cases h; rfl)
    else exact isFalse fun h => hop (by cases h; rfl)
  else exact isFalse fun h => ha (by cases h; rfl)

def AggCalls.decEq {s : Schema D} : {rs : Schema D} → DecidableEq (AggCalls D s rs)
  | [], .nil, .nil => isTrue rfl
  | _ :: _, .cons c₁ cs₁, .cons c₂ cs₂ =>
    if hc : c₁ = c₂ then
      match AggCalls.decEq cs₁ cs₂ with
      | isTrue hcs => isTrue (hc ▸ hcs ▸ rfl)
      | isFalse hcs => isFalse fun h => by cases h; exact hcs rfl
    else isFalse fun h => by cases h; exact hc rfl

instance {s rs : Schema D} : DecidableEq (AggCalls D s rs) := AggCalls.decEq

instance {s : Schema D} {ret : D.Ty} : DecidableEq (WinFn D s ret) := fun f₁ f₂ =>
  match f₁, f₂ with
  | .rowNumber, .rowNumber => isTrue rfl
  | .rank, .rank => isTrue rfl
  | .denseRank, .denseRank => isTrue rfl
  | .agg (args := a₁) op₁ cols₁ flt₁, .agg (args := a₂) op₂ cols₂ flt₂ =>
    if ha : a₁ = a₂ then by
      subst ha
      if hop : op₁ = op₂ then
        if hc : cols₁ = cols₂ then
          if hf : flt₁ = flt₂ then
            exact isTrue (by subst hop; subst hc; subst hf; rfl)
          else exact isFalse fun h => hf (by cases h; rfl)
        else exact isFalse fun h => hc (by cases h; rfl)
      else exact isFalse fun h => hop (by cases h; rfl)
    else isFalse fun h => ha (by cases h; rfl)
  | .rowNumber, .rank | .rowNumber, .denseRank | .rowNumber, .agg _ _ _
  | .rank, .rowNumber | .rank, .denseRank | .rank, .agg _ _ _
  | .denseRank, .rowNumber | .denseRank, .rank | .denseRank, .agg _ _ _
  | .agg _ _ _, .rowNumber | .agg _ _ _, .rank | .agg _ _ _, .denseRank => isFalse nofun

instance {s : Schema D} {ret : D.Ty} : DecidableEq (WinCall D s ret) := fun w₁ w₂ => by
  cases w₁ with | mk fn₁ ps₁ pb₁ ob₁ fr₁ =>
  cases w₂ with | mk fn₂ ps₂ pb₂ ob₂ fr₂ =>
  if hps : ps₁ = ps₂ then
    subst hps
    if hfn : fn₁ = fn₂ then
      if hpb : pb₁ = pb₂ then
        if hob : ob₁ = ob₂ then
          if hfr : fr₁ = fr₂ then
            exact isTrue (by subst hfn; subst hpb; subst hob; subst hfr; rfl)
          else exact isFalse fun h => hfr (by cases h; rfl)
        else exact isFalse fun h => hob (by cases h; rfl)
      else exact isFalse fun h => hpb (by cases h; rfl)
    else exact isFalse fun h => hfn (by cases h; rfl)
  else exact isFalse fun h => hps (by cases h; rfl)

def WinCalls.decEq {s : Schema D} : {ws : Schema D} → DecidableEq (WinCalls D s ws)
  | [], .nil, .nil => isTrue rfl
  | _ :: _, .cons c₁ cs₁, .cons c₂ cs₂ =>
    if hc : c₁ = c₂ then
      match WinCalls.decEq cs₁ cs₂ with
      | isTrue hcs => isTrue (hc ▸ hcs ▸ rfl)
      | isFalse hcs => isFalse fun h => by cases h; exact hcs rfl
    else isFalse fun h => by cases h; exact hc rfl

instance {s ws : Schema D} : DecidableEq (WinCalls D s ws) := WinCalls.decEq

/-! ## Mutual IR family: `Expr`, `Exprs`, `Plan`, `Rows` -/

mutual

/-- Structural syntactic equality on expressions. -/
def Expr.beq {Γ : Ctx D} {t : D.Ty} (e₁ e₂ : Expr D Γ t) : Bool :=
  match e₁ with
  | .var v₁ =>
    match e₂ with
    | .var v₂ => decide (v₁ = v₂)
    | _ => false
  | .lit c₁ =>
    match e₂ with
    | .lit c₂ => decide (c₁ = c₂)
    | _ => false
  | .call (ts := ts₁) f₁ es₁ =>
    match e₂ with
    | .call (ts := ts₂) f₂ es₂ =>
      if h : ts₁ = ts₂ then
        match h with
        | rfl => decide (f₁ = f₂) && Exprs.beq es₁ es₂
      else false
    | _ => false
  | .and a₁ b₁ =>
    match e₂ with
    | .and a₂ b₂ => Expr.beq a₁ a₂ && Expr.beq b₁ b₂
    | _ => false
  | .or a₁ b₁ =>
    match e₂ with
    | .or a₂ b₂ => Expr.beq a₁ a₂ && Expr.beq b₁ b₂
    | _ => false
  | .not a₁ =>
    match e₂ with
    | .not a₂ => Expr.beq a₁ a₂
    | _ => false
  | .ite c₁ a₁ b₁ =>
    match e₂ with
    | .ite c₂ a₂ b₂ => Expr.beq c₁ c₂ && Expr.beq a₁ a₂ && Expr.beq b₁ b₂
    | _ => false
  | .coalesce a₁ b₁ =>
    match e₂ with
    | .coalesce a₂ b₂ => Expr.beq a₁ a₂ && Expr.beq b₁ b₂
    | _ => false
  | .isNull (t := t₁) a₁ =>
    match e₂ with
    | .isNull (t := t₂) a₂ =>
      if h : t₁ = t₂ then
        match h with
        | rfl => Expr.beq a₁ a₂
      else false
    | _ => false
  | .eq (t := t₁) a₁ b₁ =>
    match e₂ with
    | .eq (t := t₂) a₂ b₂ =>
      if h : t₁ = t₂ then
        match h with
        | rfl => Expr.beq a₁ a₂ && Expr.beq b₁ b₂
      else false
    | _ => false
  | .notDistinct (t := t₁) a₁ b₁ =>
    match e₂ with
    | .notDistinct (t := t₂) a₂ b₂ =>
      if h : t₁ = t₂ then
        match h with
        | rfl => Expr.beq a₁ a₂ && Expr.beq b₁ b₂
      else false
    | _ => false
  | .scalar m₁ q₁ =>
    match e₂ with
    | .scalar m₂ q₂ => decide (m₁ = m₂) && Plan.beq q₁ q₂
    | _ => false
  | .quant (s := s₁) k₁ q₁ e₁' =>
    match e₂ with
    | .quant (s := s₂) k₂ q₂ e₂' =>
      if h : s₁ = s₂ then
        match h with
        | rfl => decide (k₁ = k₂) && Plan.beq q₁ q₂ && Expr.beq e₁' e₂'
      else false
    | _ => false
  | .opaqueOp (ts := ts₁) op₁ es₁ =>
    match e₂ with
    | .opaqueOp (ts := ts₂) op₂ es₂ =>
      if h : ts₁ = ts₂ then
        match h with
        | rfl => decide (op₁ = op₂) && Exprs.beq es₁ es₂
      else false
    | _ => false
termination_by structural e₁

/-- Structural syntactic equality on expression lists. -/
def Exprs.beq {Γ : Ctx D} {ts : Schema D} (es₁ es₂ : Exprs D Γ ts) : Bool :=
  match es₁ with
  | .nil =>
    match es₂ with
    | .nil => true
  | .cons e₁ es₁ =>
    match es₂ with
    | .cons e₂ es₂ => Expr.beq e₁ e₂ && Exprs.beq es₁ es₂
termination_by structural es₁

/-- Structural syntactic equality on plans (allowing different schema indices so
indexed constructors such as `scan` match directly). -/
def Plan.beq {Γ : Ctx D} {s₁ s₂ : Schema D} (p₁ : Plan D Γ s₁) (p₂ : Plan D Γ s₂) : Bool :=
  match p₁ with
  | .scan t₁ =>
    match p₂ with
    | .scan t₂ => decide (t₁ = t₂)
    | _ => false
  | .values rs₁ =>
    match p₂ with
    | .values rs₂ =>
      if h : s₁ = s₂ then
        match h with
        | rfl => Rows.beq rs₁ rs₂
      else false
    | _ => false
  | .filter p₁ e₁ =>
    match p₂ with
    | .filter p₂ e₂ =>
      if h : s₁ = s₂ then
        match h with
        | rfl => Plan.beq p₁ p₂ && Expr.beq e₁ e₂
      else false
    | _ => false
  | .project (s := in₁) p₁ es₁ =>
    match p₂ with
    | .project (s := in₂) p₂ es₂ =>
      if hs : s₁ = s₂ then
        if hin : in₁ = in₂ then
          match hs, hin with
          | rfl, rfl => Plan.beq p₁ p₂ && Exprs.beq es₁ es₂
        else false
      else false
    | _ => false
  | .distinct p₁ =>
    match p₂ with
    | .distinct p₂ =>
      if h : s₁ = s₂ then
        match h with
        | rfl => Plan.beq p₁ p₂
      else false
    | _ => false
  | .join (a := a₁) (b := b₁) k₁ l₁ r₁ c₁ =>
    match p₂ with
    | .join (a := a₂) (b := b₂) k₂ l₂ r₂ c₂ =>
      if hk : k₁ = k₂ then
        if ha : a₁ = a₂ then
          if hb : b₁ = b₂ then
            match hk, ha, hb with
            | rfl, rfl, rfl => Plan.beq l₁ l₂ && Plan.beq r₁ r₂ && Expr.beq c₁ c₂
          else false
        else false
      else false
    | _ => false
  | .setOp op₁ all₁ l₁ r₁ =>
    match p₂ with
    | .setOp op₂ all₂ l₂ r₂ =>
      if h : s₁ = s₂ then
        match h with
        | rfl => decide (op₁ = op₂) && decide (all₁ = all₂) && Plan.beq l₁ l₂ && Plan.beq r₁ r₂
      else false
    | _ => false
  | .limit p₁ ks₁ f₁ o₁ =>
    match p₂ with
    | .limit p₂ ks₂ f₂ o₂ =>
      if h : s₁ = s₂ then
        match h with
        | rfl => Plan.beq p₁ p₂ && decide (ks₁ = ks₂) && decide (f₁ = f₂) && decide (o₁ = o₂)
      else false
    | _ => false
  | .aggregate (s := s₁) (ks := ks₁) (as := as₁) p₁ g₁ aggs₁ =>
    match p₂ with
    | .aggregate (s := s₂) (ks := ks₂) (as := as₂) p₂ g₂ aggs₂ =>
      if hs : s₁ = s₂ then
        if hks : ks₁ = ks₂ then
          if has : as₁ = as₂ then
            match hs, hks, has with
            | rfl, rfl, rfl => Plan.beq p₁ p₂ && decide (g₁ = g₂) && decide (aggs₁ = aggs₂)
          else false
        else false
      else false
    | _ => false
  | .window (s := s₁) (ws := ws₁) p₁ calls₁ =>
    match p₂ with
    | .window (s := s₂) (ws := ws₂) p₂ calls₂ =>
      if hs : s₁ = s₂ then
        if hws : ws₁ = ws₂ then
          match hs, hws with
          | rfl, rfl => Plan.beq p₁ p₂ && decide (calls₁ = calls₂)
        else false
      else false
    | _ => false
  | .depJoin (a := a₁) (b := b₁) k₁ l₁ r₁ c₁ =>
    match p₂ with
    | .depJoin (a := a₂) (b := b₂) k₂ l₂ r₂ c₂ =>
      if hk : k₁ = k₂ then
        if ha : a₁ = a₂ then
          if hb : b₁ = b₂ then
            match hk, ha, hb with
            | rfl, rfl, rfl => Plan.beq l₁ l₂ && Plan.beq r₁ r₂ && Expr.beq c₁ c₂
          else false
        else false
      else false
    | _ => false
  | .letRel (a := a₁) b₁ body₁ =>
    match p₂ with
    | .letRel (a := a₂) b₂ body₂ =>
      if hs : s₁ = s₂ then
        if ha : a₁ = a₂ then
          match hs, ha with
          | rfl, rfl => Plan.beq b₁ b₂ && Plan.beq body₁ body₂
        else false
      else false
    | _ => false
  | .letRec (a := a₁) all₁ base₁ step₁ body₁ =>
    match p₂ with
    | .letRec (a := a₂) all₂ base₂ step₂ body₂ =>
      if hs : s₁ = s₂ then
        if ha : a₁ = a₂ then
          match hs, ha with
          | rfl, rfl => decide (all₁ = all₂) && Plan.beq base₁ base₂ && Plan.beq step₁ step₂ &&
              Plan.beq body₁ body₂
        else false
      else false
    | _ => false
  | .relRef v₁ =>
    match p₂ with
    | .relRef v₂ =>
      if h : s₁ = s₂ then
        match h with
        | rfl => decide (v₁ = v₂)
      else false
    | _ => false
  | .opaquePlan (ins := ins₁) op₁ ps₁ =>
    match p₂ with
    | .opaquePlan (ins := ins₂) op₂ ps₂ =>
      if hs : s₁ = s₂ then
        if hins : ins₁ = ins₂ then
          match hs, hins with
          | rfl, rfl => decide (op₁ = op₂) && Plans.beq ps₁ ps₂
        else false
      else false
    | _ => false
termination_by structural p₁

/-- Structural syntactic equality on plan lists. -/
def Plans.beq {Γ : Ctx D} {ss : List (Schema D)} (ps₁ ps₂ : Plans D Γ ss) : Bool :=
  match ps₁ with
  | .nil =>
    match ps₂ with
    | .nil => true
  | .cons p₁ ps₁ =>
    match ps₂ with
    | .cons p₂ ps₂ => Plan.beq p₁ p₂ && Plans.beq ps₁ ps₂
termination_by structural ps₁

/-- Structural syntactic equality on `values` row lists. -/
def Rows.beq {Γ : Ctx D} {s : Schema D} (rs₁ rs₂ : Rows D Γ s) : Bool :=
  match rs₁ with
  | .nil =>
    match rs₂ with
    | .nil => true
    | .cons _ _ => false
  | .cons es₁ rs₁ =>
    match rs₂ with
    | .nil => false
    | .cons es₂ rs₂ => Exprs.beq es₁ es₂ && Rows.beq rs₁ rs₂
termination_by structural rs₁

end

mutual

/-- `Expr.beq` is reflexive. -/
theorem Expr.beq_refl : {Γ : Ctx D} → {t : D.Ty} → (e : Expr D Γ t) → Expr.beq e e = true
  | _, _, .var _ => by simp only [Expr.beq, decide_true]
  | _, _, .lit _ => by simp only [Expr.beq, decide_true]
  | _, _, .call _ es => by
    simp only [Expr.beq, dite_true, decide_true, Bool.true_and]
    exact Exprs.beq_refl es
  | _, _, .and a b => by
    simp only [Expr.beq, Expr.beq_refl a, Expr.beq_refl b, Bool.and_self]
  | _, _, .or a b => by
    simp only [Expr.beq, Expr.beq_refl a, Expr.beq_refl b, Bool.and_self]
  | _, _, .not a => by
    simp only [Expr.beq]
    exact Expr.beq_refl a
  | _, _, .ite c a b => by
    simp only [Expr.beq, Expr.beq_refl c, Expr.beq_refl a, Expr.beq_refl b, Bool.and_self]
  | _, _, .coalesce a b => by
    simp only [Expr.beq, Expr.beq_refl a, Expr.beq_refl b, Bool.and_self]
  | _, _, .isNull a => by
    simp only [Expr.beq, dite_true]
    exact Expr.beq_refl a
  | _, _, .eq a b => by
    simp only [Expr.beq, dite_true, Expr.beq_refl a, Expr.beq_refl b, Bool.and_self]
  | _, _, .notDistinct a b => by
    simp only [Expr.beq, dite_true, Expr.beq_refl a, Expr.beq_refl b, Bool.and_self]
  | _, _, .scalar _ q => by
    simp only [Expr.beq, decide_true, Bool.true_and]
    exact Plan.beq_refl q
  | _, _, .quant _ q e => by
    simp only [Expr.beq, dite_true, decide_true, Bool.true_and, Plan.beq_refl q, Expr.beq_refl e]
  | _, _, .opaqueOp _ es => by
    simp only [Expr.beq, dite_true, decide_true, Bool.true_and]
    exact Exprs.beq_refl es

/-- `Exprs.beq` is reflexive. -/
theorem Exprs.beq_refl : {Γ : Ctx D} → {ts : Schema D} → (es : Exprs D Γ ts) →
    Exprs.beq es es = true
  | _, _, .nil => rfl
  | _, _, .cons e es => by
    simp only [Exprs.beq, Expr.beq_refl e, Exprs.beq_refl es, Bool.and_self]

/-- `Plan.beq` is reflexive. -/
theorem Plan.beq_refl : {Γ : Ctx D} → {s : Schema D} → (p : Plan D Γ s) → Plan.beq p p = true
  | _, _, .scan _ => by simp only [Plan.beq, decide_true]
  | _, _, .values rs => by
    simp only [Plan.beq, dite_true]
    exact Rows.beq_refl rs
  | _, _, .filter p e => by
    simp only [Plan.beq, dite_true, Plan.beq_refl p, Expr.beq_refl e, Bool.and_self]
  | _, _, .project p es => by
    simp only [Plan.beq, dite_true, Plan.beq_refl p, Exprs.beq_refl es, Bool.and_self]
  | _, _, .distinct p => by
    simp only [Plan.beq, dite_true]
    exact Plan.beq_refl p
  | _, _, .join _ l r c => by
    simp only [Plan.beq, dite_true, Plan.beq_refl l, Plan.beq_refl r, Expr.beq_refl c,
      Bool.and_self]
  | _, _, .setOp _ _ l r => by
    simp only [Plan.beq, dite_true, decide_true, Bool.true_and, Plan.beq_refl l, Plan.beq_refl r]
  | _, _, .limit p _ _ _ => by
    simp only [Plan.beq, dite_true, Plan.beq_refl p, decide_true, Bool.and_true]
  | _, _, .aggregate p _ _ => by
    simp only [Plan.beq, dite_true, Plan.beq_refl p, decide_true, Bool.and_true]
  | _, _, .window p _ => by
    simp only [Plan.beq, dite_true, Plan.beq_refl p, decide_true, Bool.and_true]
  | _, _, .depJoin _ l r c => by
    simp only [Plan.beq, dite_true, Plan.beq_refl l, Plan.beq_refl r, Expr.beq_refl c,
      Bool.and_self]
  | _, _, .letRel b body => by
    simp only [Plan.beq, dite_true, Plan.beq_refl b, Plan.beq_refl body, Bool.and_self]
  | _, _, .letRec _ base step body => by
    simp only [Plan.beq, dite_true, decide_true,
      Plan.beq_refl base, Plan.beq_refl step, Plan.beq_refl body, Bool.and_self]
  | _, _, .relRef _ => by simp only [Plan.beq, dite_true, decide_true]
  | _, _, .opaquePlan _ ps => by
    simp only [Plan.beq, dite_true, decide_true, Bool.true_and]
    exact Plans.beq_refl ps

/-- `Plans.beq` is reflexive. -/
theorem Plans.beq_refl : {Γ : Ctx D} → {ss : List (Schema D)} → (ps : Plans D Γ ss) →
    Plans.beq ps ps = true
  | _, _, .nil => rfl
  | _, _, .cons p ps => by
    simp only [Plans.beq, Plan.beq_refl p, Plans.beq_refl ps, Bool.and_self]

/-- `Rows.beq` is reflexive. -/
theorem Rows.beq_refl : {Γ : Ctx D} → {s : Schema D} → (rs : Rows D Γ s) →
    Rows.beq rs rs = true
  | _, _, .nil => rfl
  | _, _, .cons es rs => by
    simp only [Rows.beq, Exprs.beq_refl es, Rows.beq_refl rs, Bool.and_self]

end

mutual

/-- `Expr.beq` implies equality. -/
theorem Expr.eq_of_beq {Γ : Ctx D} {t : D.Ty} (e₁ : Expr D Γ t) :
    (e₂ : Expr D Γ t) → Expr.beq e₁ e₂ = true → e₁ = e₂ :=
  match e₁ with
  | .var v₁ => fun e₂ h => by
    cases e₂ with
    | var v₂ =>
      simp only [Expr.beq, decide_eq_true_eq] at h
      rw [h]
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .lit c₁ => fun e₂ h => by
    cases e₂ with
    | lit c₂ =>
      simp only [Expr.beq, decide_eq_true_eq] at h
      rw [h]
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .call f₁ es₁ => fun e₂ h => by
    cases e₂ with
    | call f₂ es₂ =>
      simp only [Expr.beq] at h
      split at h
      · rename_i hts; cases hts
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1, Exprs.eq_of_beq es₁ es₂ h.2]
      · cases h
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .and a₁ b₁ => fun e₂ h => by
    cases e₂ with
    | and a₂ b₂ =>
      simp only [Expr.beq, Bool.and_eq_true] at h
      rw [Expr.eq_of_beq a₁ a₂ h.1, Expr.eq_of_beq b₁ b₂ h.2]
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .or a₁ b₁ => fun e₂ h => by
    cases e₂ with
    | or a₂ b₂ =>
      simp only [Expr.beq, Bool.and_eq_true] at h
      rw [Expr.eq_of_beq a₁ a₂ h.1, Expr.eq_of_beq b₁ b₂ h.2]
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .not a₁ => fun e₂ h => by
    cases e₂ with
    | not a₂ =>
      simp only [Expr.beq] at h
      rw [Expr.eq_of_beq a₁ a₂ h]
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .ite c₁ a₁ b₁ => fun e₂ h => by
    cases e₂ with
    | ite c₂ a₂ b₂ =>
      simp only [Expr.beq, Bool.and_eq_true] at h
      rw [Expr.eq_of_beq c₁ c₂ h.1.1, Expr.eq_of_beq a₁ a₂ h.1.2, Expr.eq_of_beq b₁ b₂ h.2]
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .coalesce a₁ b₁ => fun e₂ h => by
    cases e₂ with
    | coalesce a₂ b₂ =>
      simp only [Expr.beq, Bool.and_eq_true] at h
      rw [Expr.eq_of_beq a₁ a₂ h.1, Expr.eq_of_beq b₁ b₂ h.2]
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .isNull a₁ => fun e₂ h => by
    cases e₂ with
    | isNull a₂ =>
      simp only [Expr.beq] at h
      split at h
      · rename_i ht; subst ht
        rw [Expr.eq_of_beq a₁ a₂ h]
      · cases h
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .eq a₁ b₁ => fun e₂ h => by
    cases e₂ with
    | eq a₂ b₂ =>
      simp only [Expr.beq] at h
      split at h
      · rename_i ht; subst ht
        simp only [Bool.and_eq_true] at h
        rw [Expr.eq_of_beq a₁ a₂ h.1, Expr.eq_of_beq b₁ b₂ h.2]
      · cases h
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .notDistinct a₁ b₁ => fun e₂ h => by
    cases e₂ with
    | notDistinct a₂ b₂ =>
      simp only [Expr.beq] at h
      split at h
      · rename_i ht; subst ht
        simp only [Bool.and_eq_true] at h
        rw [Expr.eq_of_beq a₁ a₂ h.1, Expr.eq_of_beq b₁ b₂ h.2]
      · cases h
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .scalar m₁ q₁ => fun e₂ h => by
    cases e₂ with
    | scalar m₂ q₂ =>
      simp only [Expr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
      have hq : q₁ = q₂ := Plan.eq_of_beq_aux q₁ q₂ rfl h.2
      rw [h.1, hq]
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .quant k₁ q₁ e₁' => fun e₂ h => by
    cases e₂ with
    | quant k₂ q₂ e₂' =>
      simp only [Expr.beq] at h
      split at h
      · rename_i hs; subst hs
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hq : q₁ = q₂ := Plan.eq_of_beq_aux q₁ q₂ rfl h.1.2
        rw [h.1.1, hq, Expr.eq_of_beq e₁' e₂' h.2]
      · cases h
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
  | .opaqueOp op₁ es₁ => fun e₂ h => by
    cases e₂ with
    | opaqueOp op₂ es₂ =>
      simp only [Expr.beq] at h
      split at h
      · rename_i hts; cases hts
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1, Exprs.eq_of_beq es₁ es₂ h.2]
      · cases h
    | _ => simp only [Expr.beq, Bool.false_eq_true] at h
termination_by structural e₁

/-- `Exprs.beq` implies equality. -/
theorem Exprs.eq_of_beq {Γ : Ctx D} {ts : Schema D} (es₁ : Exprs D Γ ts) :
    (es₂ : Exprs D Γ ts) → Exprs.beq es₁ es₂ = true → es₁ = es₂ :=
  match es₁ with
  | .nil => fun es₂ _ => by cases es₂; rfl
  | .cons e₁ es₁ => fun es₂ h => by
    cases es₂ with
    | cons e₂ es₂ =>
      simp only [Exprs.beq, Bool.and_eq_true] at h
      rw [Expr.eq_of_beq e₁ e₂ h.1, Exprs.eq_of_beq es₁ es₂ h.2]
termination_by structural es₁

theorem Plan.eq_of_beq_aux {Γ : Ctx D} {s₁ s₂ : Schema D} (p₁ : Plan D Γ s₁) :
    (p₂ : Plan D Γ s₂) → (hs : s₂ = s₁) →
    Plan.beq p₁ p₂ = true → p₁ = hs ▸ p₂ :=
  match p₁ with
  | .scan t₁ => fun p₂ hs h => by
    cases p₂ with
    | scan t₂ =>
      simp only [Plan.beq, decide_eq_true_eq] at h
      subst h; cases hs; rfl
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .values rs₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | values rs₂ =>
      simp only [Plan.beq, dite_true] at h
      rw [Rows.eq_of_beq rs₁ rs₂ h]
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .filter p₁ e₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | filter p₂ e₂ =>
      simp only [Plan.beq, dite_true, Bool.and_eq_true] at h
      have hp : p₁ = p₂ := Plan.eq_of_beq_aux p₁ p₂ rfl h.1
      rw [hp, Expr.eq_of_beq e₁ e₂ h.2]
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .project p₁ es₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | project p₂ es₂ =>
      simp only [Plan.beq, dite_true] at h
      split at h
      · rename_i hin; cases hin
        simp only [Bool.and_eq_true] at h
        have hp : p₁ = p₂ := Plan.eq_of_beq_aux p₁ p₂ rfl h.1
        rw [hp, Exprs.eq_of_beq es₁ es₂ h.2]
      · cases h
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .distinct p₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | distinct p₂ =>
      simp only [Plan.beq, dite_true] at h
      have hp : p₁ = p₂ := Plan.eq_of_beq_aux p₁ p₂ rfl h
      rw [hp]
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .join k₁ l₁ r₁ c₁ => fun p₂ hs h => by
    cases p₂ with
    | join k₂ l₂ r₂ c₂ =>
      simp only [Plan.beq] at h
      split at h
      · rename_i hk; cases hk
        split at h
        · rename_i ha; cases ha
          split at h
          · rename_i hb; cases hb
            cases hs
            simp only [Bool.and_eq_true] at h
            have hl : l₁ = l₂ := Plan.eq_of_beq_aux l₁ l₂ rfl h.1.1
            have hr : r₁ = r₂ := Plan.eq_of_beq_aux r₁ r₂ rfl h.1.2
            rw [hl, hr, Expr.eq_of_beq c₁ c₂ h.2]
          · cases h
        · cases h
      · cases h
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .setOp op₁ all₁ l₁ r₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | setOp op₂ all₂ l₂ r₂ =>
      simp only [Plan.beq, dite_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have hl : l₁ = l₂ := Plan.eq_of_beq_aux l₁ l₂ rfl h.1.2
      have hr : r₁ = r₂ := Plan.eq_of_beq_aux r₁ r₂ rfl h.2
      rw [h.1.1.1, h.1.1.2, hl, hr]
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .limit p₁ ks₁ f₁ o₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | limit p₂ ks₂ f₂ o₂ =>
      simp only [Plan.beq, dite_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have hp : p₁ = p₂ := Plan.eq_of_beq_aux p₁ p₂ rfl h.1.1.1
      rw [hp, h.1.1.2, h.1.2, h.2]
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .aggregate p₁ g₁ aggs₁ => fun p₂ hs h => by
    cases p₂ with
    | aggregate p₂ g₂ aggs₂ =>
      simp only [Plan.beq] at h
      split at h
      · rename_i hs'; cases hs'
        split at h
        · rename_i hks; cases hks
          split at h
          · rename_i has; cases has
            cases hs
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            have hp : p₁ = p₂ := Plan.eq_of_beq_aux p₁ p₂ rfl h.1.1
            rw [hp, h.1.2, h.2]
          · cases h
        · cases h
      · cases h
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .window p₁ calls₁ => fun p₂ hs h => by
    cases p₂ with
    | window p₂ calls₂ =>
      simp only [Plan.beq] at h
      split at h
      · rename_i hs'; cases hs'
        split at h
        · rename_i hws; cases hws
          cases hs
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h
          have hp : p₁ = p₂ := Plan.eq_of_beq_aux p₁ p₂ rfl h.1
          rw [hp, h.2]
        · cases h
      · cases h
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .depJoin k₁ l₁ r₁ c₁ => fun p₂ hs h => by
    cases p₂ with
    | depJoin k₂ l₂ r₂ c₂ =>
      simp only [Plan.beq] at h
      split at h
      · rename_i hk; cases hk
        split at h
        · rename_i ha; cases ha
          split at h
          · rename_i hb; cases hb
            cases hs
            simp only [Bool.and_eq_true] at h
            have hl : l₁ = l₂ := Plan.eq_of_beq_aux l₁ l₂ rfl h.1.1
            have hr : r₁ = r₂ := Plan.eq_of_beq_aux r₁ r₂ rfl h.1.2
            rw [hl, hr, Expr.eq_of_beq c₁ c₂ h.2]
          · cases h
        · cases h
      · cases h
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .letRel b₁ body₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | letRel b₂ body₂ =>
      simp only [Plan.beq, dite_true] at h
      split at h
      · rename_i ha; cases ha
        simp only [Bool.and_eq_true] at h
        have hb : b₁ = b₂ := Plan.eq_of_beq_aux b₁ b₂ rfl h.1
        have hbody : body₁ = body₂ := Plan.eq_of_beq_aux body₁ body₂ rfl h.2
        rw [hb, hbody]
      · cases h
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .letRec all₁ base₁ step₁ body₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | letRec all₂ base₂ step₂ body₂ =>
      simp only [Plan.beq, dite_true] at h
      split at h
      · rename_i ha; cases ha
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        have hbase : base₁ = base₂ := Plan.eq_of_beq_aux base₁ base₂ rfl h.1.1.2
        have hstep : step₁ = step₂ := Plan.eq_of_beq_aux step₁ step₂ rfl h.1.2
        have hbody : body₁ = body₂ := Plan.eq_of_beq_aux body₁ body₂ rfl h.2
        rw [h.1.1.1, hbase, hstep, hbody]
      · cases h
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .relRef v₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | relRef v₂ =>
      simp only [Plan.beq, dite_true, decide_eq_true_eq] at h
      rw [h]
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
  | .opaquePlan op₁ ps₁ => fun p₂ hs h => by
    subst s₂
    cases p₂ with
    | opaquePlan op₂ ps₂ =>
      simp only [Plan.beq, dite_true] at h
      split at h
      · rename_i hins; cases hins
        simp only [Bool.and_eq_true, decide_eq_true_eq] at h
        rw [h.1, Plans.eq_of_beq ps₁ ps₂ h.2]
      · cases h
    | _ => simp only [Plan.beq, Bool.false_eq_true] at h
termination_by structural p₁

/-- `Plans.beq` implies equality. -/
theorem Plans.eq_of_beq {Γ : Ctx D} {ss : List (Schema D)} (ps₁ : Plans D Γ ss) :
    (ps₂ : Plans D Γ ss) → Plans.beq ps₁ ps₂ = true → ps₁ = ps₂ :=
  match ps₁ with
  | .nil => fun ps₂ _ => by cases ps₂; rfl
  | .cons p₁ ps₁ => fun ps₂ h => by
    cases ps₂ with
    | cons p₂ ps₂ =>
      simp only [Plans.beq, Bool.and_eq_true] at h
      have hp : p₁ = p₂ := Plan.eq_of_beq_aux p₁ p₂ rfl h.1
      rw [hp, Plans.eq_of_beq ps₁ ps₂ h.2]
termination_by structural ps₁

/-- `Rows.beq` implies equality. -/
theorem Rows.eq_of_beq {Γ : Ctx D} {s : Schema D} (rs₁ : Rows D Γ s) :
    (rs₂ : Rows D Γ s) → Rows.beq rs₁ rs₂ = true → rs₁ = rs₂ :=
  match rs₁ with
  | .nil => fun rs₂ h => by
    cases rs₂ with
    | nil => rfl
    | cons _ _ => simp only [Rows.beq, Bool.false_eq_true] at h
  | .cons es₁ rs₁ => fun rs₂ h => by
    cases rs₂ with
    | nil => simp only [Rows.beq, Bool.false_eq_true] at h
    | cons es₂ rs₂ =>
      simp only [Rows.beq, Bool.and_eq_true] at h
      rw [Exprs.eq_of_beq es₁ es₂ h.1, Rows.eq_of_beq rs₁ rs₂ h.2]
termination_by structural rs₁

end

/-- `Plan.beq` implies equality when both plans share an output schema. -/
theorem Plan.eq_of_beq {Γ : Ctx D} {s : Schema D} (p₁ p₂ : Plan D Γ s)
    (h : Plan.beq p₁ p₂ = true) : p₁ = p₂ :=
  Plan.eq_of_beq_aux p₁ p₂ rfl h

instance {Γ : Ctx D} {t : D.Ty} : DecidableEq (Expr D Γ t) := fun a b =>
  if h : Expr.beq a b = true then isTrue (Expr.eq_of_beq a b h)
  else isFalse fun hab => h (hab ▸ Expr.beq_refl a)

instance {Γ : Ctx D} {ts : Schema D} : DecidableEq (Exprs D Γ ts) := fun a b =>
  if h : Exprs.beq a b = true then isTrue (Exprs.eq_of_beq a b h)
  else isFalse fun hab => h (hab ▸ Exprs.beq_refl a)

instance {Γ : Ctx D} {s : Schema D} : DecidableEq (Plan D Γ s) := fun a b =>
  if h : Plan.beq a b = true then isTrue (Plan.eq_of_beq a b h)
  else isFalse fun hab => h (hab ▸ Plan.beq_refl a)

instance {Γ : Ctx D} {ss : List (Schema D)} : DecidableEq (Plans D Γ ss) := fun a b =>
  if h : Plans.beq a b = true then isTrue (Plans.eq_of_beq a b h)
  else isFalse fun hab => h (hab ▸ Plans.beq_refl a)

instance {Γ : Ctx D} {s : Schema D} : DecidableEq (Rows D Γ s) := fun a b =>
  if h : Rows.beq a b = true then isTrue (Rows.eq_of_beq a b h)
  else isFalse fun hab => h (hab ▸ Rows.beq_refl a)

instance {params out : Schema D} : DecidableEq (Query D params out) := fun q₁ q₂ => by
  cases q₁ with | mk full₁ p₁ o₁ f₁ off₁ out₁ =>
  cases q₂ with | mk full₂ p₂ o₂ f₂ off₂ out₂ =>
  if hf : full₁ = full₂ then
    subst hf
    if hp : p₁ = p₂ then
      if ho : o₁ = o₂ then
        if hfe : f₁ = f₂ then
          if hoff : off₁ = off₂ then
            if hout : out₁ = out₂ then
              exact isTrue (by subst hp; subst ho; subst hfe; subst hoff; subst hout; rfl)
            else exact isFalse fun h => hout (by cases h; rfl)
          else exact isFalse fun h => hoff (by cases h; rfl)
        else exact isFalse fun h => hfe (by cases h; rfl)
      else exact isFalse fun h => ho (by cases h; rfl)
    else exact isFalse fun h => hp (by cases h; rfl)
  else exact isFalse fun h => hf (by cases h; rfl)

/-! ## Canonical structural sort keys -/

/-- Zero-based column index inside its schema. -/
def Col.toNat {D : Dialect} : {s : Schema D} → {t : D.Ty} → Col s t → Nat
  | _, _, .here => 0
  | _, _, .there c => c.toNat + 1

/-- Frame depth and column index of a variable, used for canonical ordering. -/
def Var.toPair {D : Dialect} : {Γ : Ctx D} → {t : D.Ty} → Var Γ t → Nat × Nat
  | _, _, .here c => (0, c.toNat)
  | _, _, .there v => let (d, i) := v.toPair; (d + 1, i)

/-- Strict lexicographic order on `List Nat`. -/
def listNatLt : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => if x == y then listNatLt xs ys else x < y

/-- Zero-based relation-variable depth inside its context. -/
def RelVar.toNat {D : Dialect} : {Γ : Ctx D} → {a : Schema D} → RelVar Γ a → Nat
  | _, _, .here => 0
  | _, _, .there v => v.toNat + 1

/-- Structural sort key for a `SortKey` list. -/
def sortKeysKey {s : Schema D} (ks : List (SortKey s)) : List Nat :=
  ks.length :: ks.flatMap fun k =>
    [k.col.toNat, if k.desc then 1 else 0, if k.nullsFirst then 1 else 0]

mutual

/-- Structural sort key for an expression, used to canonically orient equalities
and order commuting filters during equivalence checking. Includes dialect value
and operator keys, `opaqueOp` name/payload bytes, and recursive subquery plan keys. -/
def Expr.sortKey {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → List Nat
  | _, .var v => let (d, i) := v.toPair; [0, d, i]
  | _, .lit none => [1, 0]
  | t, .lit (some v) => 1 :: 1 :: D.valSortKey t v
  | _, .eq a b => 2 :: a.sortKey ++ b.sortKey
  | _, .notDistinct a b => 3 :: a.sortKey ++ b.sortKey
  | _, .and a b => 4 :: a.sortKey ++ b.sortKey
  | _, .or a b => 5 :: a.sortKey ++ b.sortKey
  | _, .not a => 6 :: a.sortKey
  | _, .isNull a => 7 :: a.sortKey
  | _, .call f es => 8 :: D.opSortKey f ++ es.sortKey
  | _, .ite c a b => 9 :: c.sortKey ++ a.sortKey ++ b.sortKey
  | _, .coalesce a b => 10 :: a.sortKey ++ b.sortKey
  | _, .scalar m p =>
    11 :: (match m with | .errorOnMany => 0 | .anyRow => 1) :: p.sortKey
  | _, .quant q p e =>
    12 :: (match q with | .any => 0 | .all => 1) :: p.sortKey ++ e.sortKey
  | _, .opaqueOp op es =>
    13 :: strSortKey op.name ++ strSortKey op.payload ++ es.sortKey

/-- Structural sort key for an expression list. -/
def Exprs.sortKey {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → List Nat
  | _, .nil => []
  | _, .cons e es => e.sortKey ++ es.sortKey

/-- Structural sort key for a `Rows` list. -/
def Rows.sortKey {Γ : Ctx D} : {s : Schema D} → Rows D Γ s → List Nat
  | _, .nil => [0]
  | _, .cons es rs => 1 :: es.sortKey ++ rs.sortKey

/-- Structural sort key for a `Plan`, used to break ties in join-leaf canonicalization
(e.g. self-joins, `values`, `relRef`) and distinguish subqueries in `Expr.sortKey`. -/
def Plan.sortKey {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → List Nat
  | _, .scan t => 0 :: strSortKey t.name
  | _, .values rs => 1 :: rs.sortKey
  | _, .filter p e => 2 :: p.sortKey ++ e.sortKey
  | _, .project p es => 3 :: p.sortKey ++ es.sortKey
  | _, .distinct p => 4 :: p.sortKey
  | _, .join k l r c => 5 :: k.ctorIdx :: l.sortKey ++ r.sortKey ++ c.sortKey
  | _, .setOp op all l r =>
    6 :: op.ctorIdx :: (if all then 1 else 0) :: l.sortKey ++ r.sortKey
  | _, .limit p ks fetch offset =>
    7 :: (fetch.map (· + 1)).getD 0 :: offset :: sortKeysKey ks ++ p.sortKey
  | _, .aggregate p g _ =>
    8 :: (match g with | .scalar => [0] | .keys _ => [1]) ++ p.sortKey
  | _, .window p _ => 9 :: p.sortKey
  | _, .depJoin k l r c => 10 :: k.ctorIdx :: l.sortKey ++ r.sortKey ++ c.sortKey
  | _, .letRel b body => 11 :: b.sortKey ++ body.sortKey
  | _, .letRec all base step body =>
    12 :: (if all then 1 else 0) :: base.sortKey ++ step.sortKey ++ body.sortKey
  | _, .relRef v => [13, v.toNat]
  | _, .opaquePlan op ps =>
    14 :: strSortKey op.name ++ strSortKey op.payload ++ ps.sortKey

/-- Structural sort key for a `Plans` list. -/
def Plans.sortKey {Γ : Ctx D} : {ss : List (Schema D)} → Plans D Γ ss → List Nat
  | _, .nil => []
  | _, .cons p ps => p.sortKey ++ ps.sortKey

end

/-! ## AST node-size bounds (anti-blowup guards) -/

mutual

/-- Total AST node count of an expression (including nested subquery plans). -/
def Expr.nodeSize {Γ : Ctx D} : {t : D.Ty} → Expr D Γ t → Nat
  | _, .var _ | _, .lit _ => 1
  | _, .eq a b | _, .notDistinct a b | _, .and a b | _, .or a b | _, .coalesce a b =>
    1 + a.nodeSize + b.nodeSize
  | _, .not a | _, .isNull a => 1 + a.nodeSize
  | _, .call _ es | _, .opaqueOp _ es => 1 + es.nodeSize
  | _, .ite c a b => 1 + c.nodeSize + a.nodeSize + b.nodeSize
  | _, .scalar _ p => 1 + p.nodeSize
  | _, .quant _ p e => 1 + p.nodeSize + e.nodeSize

/-- Total AST node count of an expression list. -/
def Exprs.nodeSize {Γ : Ctx D} : {ts : Schema D} → Exprs D Γ ts → Nat
  | _, .nil => 0
  | _, .cons e es => e.nodeSize + es.nodeSize

/-- Total AST node count of a `Rows` list. -/
def Rows.nodeSize {Γ : Ctx D} : {s : Schema D} → Rows D Γ s → Nat
  | _, .nil => 0
  | _, .cons es rs => 1 + es.nodeSize + rs.nodeSize

/-- Total AST node count of a `Plan`. -/
def Plan.nodeSize {Γ : Ctx D} : {s : Schema D} → Plan D Γ s → Nat
  | _, .scan _ | _, .relRef _ => 1
  | _, .values rs => 1 + rs.nodeSize
  | _, .filter p e => 1 + p.nodeSize + e.nodeSize
  | _, .project p es => 1 + p.nodeSize + es.nodeSize
  | _, .distinct p | _, .limit p _ _ _ | _, .aggregate p _ _ | _, .window p _ =>
    1 + p.nodeSize
  | _, .join _ l r c | _, .depJoin _ l r c => 1 + l.nodeSize + r.nodeSize + c.nodeSize
  | _, .setOp _ _ l r | _, .letRel l r => 1 + l.nodeSize + r.nodeSize
  | _, .letRec _ base step body => 1 + base.nodeSize + step.nodeSize + body.nodeSize
  | _, .opaquePlan _ ps => 1 + ps.nodeSize

/-- Total AST node count of a `Plans` list. -/
def Plans.nodeSize {Γ : Ctx D} : {ss : List (Schema D)} → Plans D Γ ss → Nat
  | _, .nil => 0
  | _, .cons p ps => p.nodeSize + ps.nodeSize

end

/-- Number of rows in a `Rows` list. -/
def Rows.length {Γ : Ctx D} {s : Schema D} : Rows D Γ s → Nat
  | .nil => 0
  | .cons _ rs => rs.length + 1

end Sqlemma
