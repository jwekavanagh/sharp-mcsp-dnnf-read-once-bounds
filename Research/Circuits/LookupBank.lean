import Mathlib.Data.Fintype.BigOperators
import Research.Foundations.B2
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

namespace Research.LookupBank
open Research.B2
abbrev Bits (r : ℕ) := Fin r → Bool
variable {n k r : ℕ} {A : Set (Table n)}

/-- A shared prefix can be closed by any continuation on its live wires. -/
def Store (A : Set (Table n)) (k : ℕ) : Prop :=
  ∃ (m : ℕ) (env : Bits n → Bits m),
    (∀ f ∈ A, ∃ w : Wire m, ∀ x, w.eval (env x) = f x) ∧
    ∀ c : Circuit m, MCSP (fun x => c.eval (env x)) (k+c.cost)

theorem start (n : ℕ) : Store (Set.range (fun i : Fin n => fun x : Bits n => x i)) 0 := by
  refine ⟨n,id,?_,fun c => ⟨c,rfl,by simp⟩⟩
  rintro _ ⟨i,rfl⟩
  exact ⟨.input i,fun _ => rfl⟩

theorem Store.keep {B : Set (Table n)} {j : ℕ} (h : Store A k) (sub : B ⊆ A)
    (le : k ≤ j) : Store B j := by
  obtain ⟨m,e,av,close⟩ := h
  refine ⟨m,e,fun f hf => av f (sub hf),fun c => ?_⟩
  obtain ⟨d,he,hc⟩ := close c
  exact ⟨d,he,hc.trans (Nat.add_le_add_right le _)⟩

theorem Store.constant (h : Store A k) (b : Bool) : Store (insert (fun _ => b) A) k := by
  obtain ⟨m,e,av,close⟩ := h
  refine ⟨m,e,?_,close⟩
  rintro f (rfl|hf)
  · exact ⟨.const b,fun _ => rfl⟩
  exact av _ hf

theorem Store.gate {f g : Table n} (h : Store A k) (op : Gate) (hf : f ∈ A) (hg : g ∈ A) :
    Store (insert (fun x => op (f x) (g x)) A) (k+1) := by
  obtain ⟨m,e,av,close⟩ := h
  obtain ⟨u,hu⟩ := av _ hf
  obtain ⟨v,hv⟩ := av _ hg
  refine ⟨m+1,fun x => Fin.cases (op (u.eval (e x)) (v.eval (e x))) (e x),?_,fun c => ?_⟩
  · rintro t (rfl|ht)
    · exact ⟨.input 0,fun x => congrArg₂ op (hu x) (hv x)⟩
    obtain ⟨w,hw⟩ := av _ ht
    exact ⟨w.lift,fun x => (Wire.eval_lift w _ _).trans (hw x)⟩
  · obtain ⟨d,he,hc⟩ := close (.gate op u v c)
    exact ⟨d,he,by simp only [Circuit.cost] at hc; omega⟩

theorem Store.finish {f : Table n} (h : Store A k) (hf : f ∈ A) : MCSP f k := by
  obtain ⟨m,e,av,close⟩ := h
  obtain ⟨w,hw⟩ := av _ hf
  obtain ⟨d,he,hc⟩ := close (.output w)
  exact ⟨d,he.trans (funext hw),hc⟩

theorem Store.bulk {I : Type} [Fintype I] (h : Store A k) (f : I → Table n) (c : ℕ)
    (one : ∀ i B j, A ⊆ B → Store B j → Store (insert (f i) B) (j+c)) :
    Store (Set.range f ∪ A) (k+Fintype.card I*c) := by
  classical
  suffices ∀ s : Finset I, Store (f '' (s : Set I) ∪ A) (k+s.card*c) by
    simpa only [Finset.coe_univ,Set.image_univ,Finset.card_univ] using this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using h
  | @insert i s hi ih =>
    simp only [Finset.coe_insert,Set.image_insert_eq,Finset.card_insert_of_notMem hi,
      add_mul,one_mul]
    apply (one i _ _ Set.subset_union_right ih).keep _ (by omega)
    rintro x ((hx|hx)|hx)
    · exact Or.inl hx
    · exact Or.inr (Or.inl hx)
    exact Or.inr (Or.inr hx)

def test (u : Fin r → Table n) (w : Bits r) : Table n :=
  fun x => decide ((fun i => u i x) = w)

theorem Store.decoder (h : Store A k) (u : Fin r → Table n) (hu : ∀ i, u i ∈ A) :
    Store (Set.range (test u) ∪ A) (k+2*2^r) := by
  induction r with
  | zero =>
    refine (h.constant true).keep ?_ (by omega)
    rintro f (⟨w,rfl⟩|hf)
    · left
      funext x
      exact decide_eq_true (Subsingleton.elim _ _)
    exact Or.inr hf
  | succ r ih =>
    let t := fun i : Fin r => u i.succ
    have prev := ih t (fun i => hu i.succ)
    have all := prev.bulk (test u) 1 (by
      intro w B j sub hb
      let v := fun i : Fin r => w i.succ
      have eq : test u w = fun x => test t v x && decide (u 0 x = w 0) := by
        funext x
        apply Bool.eq_iff_iff.mpr
        simp only [test,Bool.and_eq_true,decide_eq_true_eq]
        constructor
        · intro e
          exact ⟨funext fun i => congrFun e i.succ,congrFun e 0⟩
        · rintro ⟨e,e0⟩
          exact funext (Fin.cases e0 (fun i => congrFun e i))
      rw [eq]
      exact hb.gate (fun a b => a && decide (b = w 0))
        (sub (Or.inl ⟨v,rfl⟩)) (sub (Or.inr (hu 0))))
    apply all.keep
    · intro f hf; exact hf.imp_right Or.inr
    · simp [Bits,pow_succ]; omega

def word (u : Fin r → Table n) (w : Bits r) : Table n :=
  fun x => decide (∃ i, w i = true ∧ u i x = true)

theorem Store.words (h : Store A k) (u : Fin r → Table n) (hu : ∀ i, u i ∈ A) :
    Store (Set.range (word u) ∪ A) (k+2^r) := by
  induction r with
  | zero =>
    refine (h.constant false).keep ?_ (by omega)
    rintro f (⟨w,rfl⟩|hf)
    · left
      funext x
      simp [word]
    exact Or.inr hf
  | succ r ih =>
    let t := fun i : Fin r => u i.succ
    have prev := ih t (fun i => hu i.succ)
    let extend := fun w : Bits r => fun x => word t w x || u 0 x
    have all := prev.bulk extend 1 (fun w _ _ sub hb =>
      hb.gate (· || ·) (sub (Or.inl ⟨w,rfl⟩)) (sub (Or.inr (hu 0))))
    apply all.keep
    · rintro f (⟨w,rfl⟩|hf)
      · cases e : w 0
        · right; left
          refine ⟨fun i => w i.succ,?_⟩
          funext x
          apply Bool.eq_iff_iff.mpr
          simp only [word,decide_eq_true_eq]
          conv => rhs; rw [Fin.exists_fin_succ]
          simp [e,t]
        · left
          refine ⟨fun i => w i.succ,?_⟩
          funext x
          apply Bool.eq_iff_iff.mpr
          simp only [extend,word,Bool.or_eq_true,decide_eq_true_eq]
          conv => rhs; rw [Fin.exists_fin_succ]
          simp [e,t,or_comm]
      exact Or.inr (Or.inr hf)
    · simp [Bits,pow_succ]; omega
def disj (u : Fin r → Table n) : Table n :=
  word u (fun _ => true)

theorem Store.disjoin (h : Store A k) (u : Fin (r+1) → Table n) (hu : ∀ i, u i ∈ A) :
    Store (insert (disj u) A) (k+r) := by
  induction r with
  | zero =>
    have e : disj u = u 0 := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp [disj,word,Fin.exists_fin_succ]
    rw [e]
    exact h.keep (Set.insert_subset (hu _) (Set.Subset.refl _)) (by omega)
  | succ r ih =>
    let t := fun i : Fin (r+1) => u i.succ
    have prev := ih t (fun i => hu i.succ)
    have e : disj u = fun x => u 0 x || disj t x := by
      funext x
      apply Bool.eq_iff_iff.mpr
      simp only [disj,word,Bool.or_eq_true,decide_eq_true_eq]
      conv => lhs; rw [Fin.exists_fin_succ]
      simp only [true_and,t]
    rw [e]
    exact (prev.gate (f := u 0) (g := disj t) (· || ·) (Or.inr (hu 0)) (Set.mem_insert _ _)).keep
      (fun _ hf => hf.imp_right Or.inr) (by omega)

variable {a b c p q l : ℕ}
abbrev Data (q p l : ℕ) := Fin q → Fin p → Bits l

def mask (mid : Fin p → Table n) (low : Fin l → Table n)
    (iw : Fin p × Bits l) : Table n :=
  fun x => mid iw.1 x && word low iw.2 x

def lookup (high : Fin q → Table n) (mid : Fin p → Table n) (low : Fin l → Table n)
    (d : Data q p l) : Table n :=
  disj (fun j x => high j x && disj (fun i => mask mid low (i,d j i)) x)

theorem Store.pack (h : Store A k)
    (high : Fin (q+1) → Table n) (mid : Fin (p+1) → Table n) (low : Fin l → Table n)
    (hh : ∀ j, high j ∈ A) (hm : ∀ i, mid i ∈ A) (hl : ∀ z, low z ∈ A)
    (d : Data (q+1) (p+1) l) :
    MCSP (lookup high mid low d) (k+(p+2)*2^l+(q+1)*(p+1)+q) := by
  have words := h.words low hl
  have bank := words.bulk (mask mid low) 1 (fun iw _ _ sub hb =>
    hb.gate (· && ·) (sub (Or.inr (hm iw.1))) (sub (Or.inl ⟨iw.2,rfl⟩)))
  let rows := fun j x => high j x && disj (fun i => mask mid low (i,d j i)) x
  have all := bank.bulk rows (p+1) (by
    intro j B cost sub hb
    let u := fun i => mask mid low (i,d j i)
    have sum := hb.disjoin u (fun i => sub (Or.inl ⟨(i,d j i),rfl⟩))
    have add := sum.gate (f := high j) (g := disj u) (· && ·)
      (Or.inr (sub (Or.inr (Or.inr (hh j))))) (Or.inl rfl)
    exact add.keep (fun _ hf => hf.imp_right Or.inr) (by omega))
  have last := all.disjoin rows (fun j => Or.inl ⟨j,rfl⟩)
  have res := last.finish (f := disj rows) (Or.inl rfl)
  simp only [Bits,Fintype.card_prod,Fintype.card_fin,Fintype.card_fun,Fintype.card_bool,mul_one] at res
  convert res using 1 <;> first | rfl | ring

variable (H : Fin a → Table n) (M : Fin b → Table n) (L : Fin c → Table n)
  (hi : Fin q → Bits a) (mi : Fin p → Bits b) (lo : Fin l → Bits c)

def packed (d : Data q p l) : Table n :=
  lookup (test H ∘ hi) (test M ∘ mi) (test L ∘ lo) d

def cost (a b c q p l : ℕ) := 2*2^a+2*2^b+2*2^c+(p+1)*2^l+q*p+q

theorem physical (h : Store A k) (hh : ∀ i, H i ∈ A) (hm : ∀ i, M i ∈ A)
    (hl : ∀ i, L i ∈ A) (hq : 0 < q) (hp : 0 < p) (d : Data q p l) :
    MCSP (packed H M L hi mi lo d) (k+cost a b c q p l) := by
  cases q with
  | zero => omega
  | succ q =>
    cases p with
    | zero => omega
    | succ p =>
      have x := h.decoder H hh
      have y := x.decoder M (fun i => Or.inr (hm i))
      have z := y.decoder L (fun i => Or.inr (Or.inr (hl i)))
      obtain ⟨w,e,le⟩ := z.pack (test H ∘ hi) (test M ∘ mi) (test L ∘ lo)
        (fun j => Or.inr (Or.inr (Or.inl ⟨hi j,rfl⟩)))
        (fun i => Or.inr (Or.inl ⟨mi i,rfl⟩)) (fun i => Or.inl ⟨lo i,rfl⟩) d
      exact ⟨w,e,by unfold cost; ring_nf at le ⊢; omega⟩

theorem readBit (ih : Function.Injective hi) (im : Function.Injective mi)
    (il : Function.Injective lo) (d : Data q p l) (x : Bits n) (j : Fin q) (i : Fin p) (z : Fin l)
    (eh : (fun t => H t x) = hi j) (em : (fun t => M t x) = mi i)
    (el : (fun t => L t x) = lo z) :
    packed H M L hi mi lo d x = d j i z := by
  apply Bool.eq_iff_iff.mpr
  simp only [packed,lookup,disj,word,mask,Function.comp_apply,test,decide_eq_true_eq,
    Bool.and_eq_true,true_and,eh,em,el,ih.eq_iff,im.eq_iff,il.eq_iff]
  simp

def Covers (side : Bits n → Bool) : Prop :=
  ∀ b j i z, ∃ x, side x = b ∧ (fun t => H t x) = hi j ∧
    (fun t => M t x) = mi i ∧ (fun t => L t x) = lo z

theorem recover (ih : Function.Injective hi) (im : Function.Injective mi)
    (il : Function.Injective lo) (side : Bits n → Bool) (cover : Covers H M L hi mi lo side)
    (s : Bool) (d e : Data q p l)
    (eq : ∀ x, side x = s → packed H M L hi mi lo d x = packed H M L hi mi lo e x) :
    d = e := by
  funext j i z
  obtain ⟨x,hx,eh,em,el⟩ := cover s j i z
  have read := fun w => readBit H M L hi mi lo ih im il w x j i z eh em el
  exact (read d).symm.trans ((eq x hx).trans (read e))

theorem payload (q p l : ℕ) : Fintype.card (Data q p l) = 2^(q*p*l) := by
  simp only [Data,Bits,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,← pow_mul]
  congr 1
  ring

end Research.LookupBank

#print axioms Research.LookupBank.start
#print axioms Research.LookupBank.Store.keep
#print axioms Research.LookupBank.Store.constant
#print axioms Research.LookupBank.Store.gate
#print axioms Research.LookupBank.Store.finish
#print axioms Research.LookupBank.Store.bulk
#print axioms Research.LookupBank.Store.decoder
#print axioms Research.LookupBank.Store.words
#print axioms Research.LookupBank.Store.disjoin
#print axioms Research.LookupBank.Store.pack
#print axioms Research.LookupBank.physical
#print axioms Research.LookupBank.readBit
#print axioms Research.LookupBank.recover
#print axioms Research.LookupBank.payload
