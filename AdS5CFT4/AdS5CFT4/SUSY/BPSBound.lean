import AdS5CFT4.SUSY.BPSRoots
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Sharp radial shortening bound from eight odd adjoint pairs
The representation is explicit input. On its common invariant pre-Hilbert
domain, no completeness, bounded generators or nonperturbative field theory
are assumed. The Cartan combination is not an input: BPSRoots computes it
from the actual supertwistor anticommutators. -/
noncomputable section
namespace AdS5CFT4.SUSY.Super.BPS
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

structure RadialRepresentation (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℂ V] where
  op : SMat →ₗ[ℂ] Module.End ℂ V
  odd_law : ∀a, op (ac a)=(op (raising a)).comp (op (partner a))+
        (op (partner a)).comp (op (raising a))
  radial_adj : ∀a v w, inner ℂ v (op (partner a) w)=inner ℂ (op (raising a) v) w

variable (R : RadialRepresentation V)

theorem reverse_adj (a : Roots) (v w : V) :
    inner ℂ v (R.op (raising a) w)=inner ℂ (R.op (partner a) v) w := by
  have h := congrArg (starRingEnd ℂ) (R.radial_adj a w v)
  simpa only [inner_conj_symm] using h.symm

theorem pair_expect (a : Roots) (v : V) :
    inner ℂ v (R.op (ac a) v)=
      (‖R.op (raising a) v‖ : ℂ)^2+(‖R.op (partner a) v‖ : ℂ)^2 := by
  rw [R.odd_law,LinearMap.add_apply,LinearMap.comp_apply,LinearMap.comp_apply,
    inner_add_right,reverse_adj R a v (R.op (partner a) v),R.radial_adj a v (R.op (raising a) v),inner_self_eq_norm_sq_to_K,
    inner_self_eq_norm_sq_to_K,add_comm]
  rfl

/-- Common shortening argument for any finite family of the realized odd
roots for which a Cartan anticommutator sum has actually been computed. -/
theorem family_norm {ι : Type*} [Fintype ι] (r : ι → Roots) (C : SMat) (s : ℝ)
    (mat : ∑ i, ac (r i)=(s:ℂ) • (energy-C))
    (v : V) (Δ J : ℝ) (hE : R.op energy v=(Δ:ℂ) • v) (hJ : R.op C v=(J:ℂ) • v) :
    s*(Δ-J)*‖v‖^2=∑ i, (‖R.op (raising (r i)) v‖^2+‖R.op (partner (r i)) v‖^2) := by
  have h := congrArg (fun A : SMat ↦ inner ℂ v (R.op A v)) mat
  simp only [map_sum,LinearMap.sum_apply,inner_sum,pair_expect R,map_smul,
    map_sub,LinearMap.smul_apply,LinearMap.sub_apply,hE,hJ,inner_smul_right,inner_sub_right,
    inner_self_eq_norm_sq_to_K] at h
  have hc : ((∑ i, (‖R.op (raising (r i)) v‖^2+‖R.op (partner (r i)) v‖^2) : ℝ):ℂ) =
      ((s*(Δ-J)*‖v‖^2:ℝ):ℂ) := by
    push_cast; rw [h]
    change (s:ℂ)*((Δ:ℂ)*(‖v‖:ℂ)^2-(J:ℂ)*(‖v‖:ℂ)^2)=(s:ℂ)*((Δ:ℂ)-(J:ℂ))*(‖v‖:ℂ)^2
    ring
  exact_mod_cast hc.symm

theorem family_bound {ι : Type*} [Fintype ι] (r : ι→Roots) (C : SMat) {s : ℝ} (hs : 0<s)
    (mat : ∑ i, ac (r i)=(s:ℂ) • (energy-C)) {v : V} (hv : v≠0)
    {Δ J : ℝ} (hE : R.op energy v=(Δ:ℂ) • v) (hJ : R.op C v=(J:ℂ) • v) : J≤Δ := by
  have h:=family_norm R r C s mat v Δ J hE hJ
  have nn : 0≤∑ i, (‖R.op (raising (r i)) v‖^2+‖R.op (partner (r i)) v‖^2) :=
    Finset.sum_nonneg fun _ _ ↦ by positivity
  have hn : 0<‖v‖^2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (nonneg_of_mul_nonneg_left (h.trans_ge nn) hn) hs)

theorem family_short {ι : Type*} [Fintype ι] (r : ι→Roots) (C : SMat) {s : ℝ} (hs : 0<s)
    (mat : ∑ i, ac (r i)=(s:ℂ) • (energy-C)) {v : V} (hv : v≠0)
    {Δ J : ℝ} (hE : R.op energy v=(Δ:ℂ) • v) (hJ : R.op C v=(J:ℂ) • v) :
    Δ=J ↔ ∀i, R.op (raising (r i)) v=0 ∧ R.op (partner (r i)) v=0 := by
  have sum:=family_norm R r C s mat v Δ J hE hJ
  constructor
  · rintro rfl
    have hz : ∑ i, (‖R.op (raising (r i)) v‖^2+‖R.op (partner (r i)) v‖^2)=0 := by simpa using sum.symm
    intro a
    have term:=(Finset.sum_eq_zero_iff_of_nonneg (fun i (_ : i∈(Finset.univ : Finset ι)) ↦
      (show 0≤‖R.op (raising (r i)) v‖^2+‖R.op (partner (r i)) v‖^2 by positivity))).mp hz a (Finset.mem_univ _)
    constructor <;> apply norm_eq_zero.mp <;> nlinarith [sq_nonneg ‖R.op (raising (r a)) v‖,sq_nonneg ‖R.op (partner (r a)) v‖]
  · intro h
    simp only [fun i ↦ (h i).1,fun i ↦ (h i).2,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow,add_zero,Finset.sum_const_zero] at sum
    have hp : ‖v‖^2≠0 := ne_of_gt (sq_pos_of_pos (norm_pos_iff.mpr hv))
    have hz := (mul_eq_zero.mp sum).resolve_right hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hs.ne')

/-- Exact sum of descendant norms on a simultaneous energy and R-charge
eigenstate. Normalization is arbitrary, including nonunit-norm states. -/
theorem norm_sum (v : V) (Δ J : ℝ) (hE : R.op energy v=(Δ:ℂ) • v)
    (hJ : R.op charge v=(J:ℂ) • v) :
    4*(Δ-J)*‖v‖^2=∑ a : Roots, (‖R.op (raising a) v‖^2+‖R.op (partner a) v‖^2) :=
  family_norm R id charge 4 (by simpa using compact_cartan_sum) v Δ J hE hJ

theorem positive_bound {v : V} (hv : v≠0) {Δ J : ℝ} (hE : R.op energy v=(Δ:ℂ) • v)
    (hJ : R.op charge v=(J:ℂ) • v) : J ≤ Δ :=
  family_bound R id charge (s:=4) (by norm_num) (by simpa using compact_cartan_sum) hv hE hJ

/-- Saturation is equivalent to annihilation by every selected odd root
and its radial adjoint. A scalar with charge k therefore has Δ=k if short,
but the existence of its interacting Hilbert-space state is not concluded. -/
theorem short_iff {v : V} (hv : v≠0) {Δ J : ℝ} (hE : R.op energy v=(Δ:ℂ) • v)
    (hJ : R.op charge v=(J:ℂ) • v) :
    Δ=J ↔ ∀a : Roots, R.op (raising a) v=0 ∧ R.op (partner a) v=0 :=
  family_short R id charge (s:=4) (by norm_num) (by simpa using compact_cartan_sum) hv hE hJ

#print axioms norm_sum
#print axioms positive_bound
#print axioms short_iff
end AdS5CFT4.SUSY.Super.BPS
