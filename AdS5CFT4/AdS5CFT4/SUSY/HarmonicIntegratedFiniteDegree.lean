import AdS5CFT4.SUSY.HarmonicIntegratedCharges
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
/-! Exact finite total-oscillator-degree blocks of the actual
integrated two-singleton operator. Every state of bounded
degree has coordinates in a finite occupation set, and the
true angular dynamics preserves this grading. This is an
actual closed cutoff for H, not an arbitrary separate
one-site truncation claimed to preserve noncompact generators. -/
noncomputable section
namespace AdS5CFT4.SUSY.HarmonicPair
open Finset
open scoped Classical BigOperators
open AdS5CFT4.Perturbative.HarmonicCut (Species)

def degree (o:Occ) : ℕ := (basisWord o).length

lemma actual_degree (o:Occ) : degree o=(∑q∈o.1.support,o.1 q)+o.2.card := by
  simp only [degree,basisWord,List.length_append,List.length_map,List.length_ofFn,bosModes,
    List.length_flatMap,List.length_replicate]
  rw [←List.sum_toFinset _ (Finset.nodup_toList o.1.support)]
  simp

lemma degree_bounds_coordinate (o:Occ) (D:ℕ) (h:degree o≤D) (q:Bool×BI) : o.1 q≤D := by
  rw [actual_degree] at h
  by_cases H:q∈o.1.support
  · have A:=single_le_sum (f:=fun r=>o.1 r) (fun r _=>Nat.zero_le _) H
    omega
  · rw [Finsupp.notMem_support_iff.mp H]
    exact Nat.zero_le D

def boundedCode (D:ℕ) (o:{o:Occ // degree o≤D}) :
    ((Bool×BI)→Fin (D+1))×Finset (Bool×Fin 4) :=
  (fun q=>⟨o.val.1 q,Nat.lt_succ_of_le (degree_bounds_coordinate o.val D o.property q)⟩,o.val.2)

theorem boundedCode_injective (D:ℕ) : Function.Injective (boundedCode D) := by
  intro u v H
  apply Subtype.ext
  apply Prod.ext
  · apply Finsupp.ext
    intro q
    exact congrArg (fun c:((Bool×BI)→Fin (D+1))×Finset (Bool×Fin 4)=>(c.1 q).val) H
  · exact congrArg (fun c:((Bool×BI)→Fin (D+1))×Finset (Bool×Fin 4)=>c.2) H

instance degreeFinite (D:ℕ) : Finite {o:Occ // degree o≤D} :=
  Finite.of_injective (boundedCode D) (boundedCode_injective D)

def degreePhase (z:ℂ) : PairOp := uniformPhase (fun _=>z) (fun _=>z)

lemma degree_word_scale (z:ℂ) (xs:List Leg) : wordScale (fun _=>z) (fun _=>z) xs=z^xs.length := by
  induction xs with
  | nil=>rfl
  | cons x xs IH=>
    have E:letterScale (fun _=>z) (fun _=>z) x.2=z := by cases x.2 <;> rfl
    change letterScale (fun _=>z) (fun _=>z) x.2*wordScale (fun _=>z) (fun _=>z) xs=z^(xs.length+1)
    rw [IH,E,pow_succ,mul_comm]

lemma degree_basis_phase (z:ℂ) (o:Occ) : degreePhase z (basis o)=z^degree o • basis o := by
  rw [←actual_basis_word o]
  exact (uniform_word _ _ _).trans (by rw [degree_word_scale,degree])

lemma degree_coord (z:ℂ) (o:Occ) :
    (basis.coord o).comp (degreePhase z)=z^degree o • basis.coord o := by
  apply basis.ext
  intro t
  simp only [LinearMap.comp_apply,degree_basis_phase,map_smul,LinearMap.smul_apply,
    Module.Basis.coord_apply,Module.Basis.repr_self_apply]
  by_cases E:t=o <;> simp [E]

theorem integrated_degree_preserved (u v:Occ) (D:degree u≠degree v) :
    basis.coord v (integratedH (basis u))=0 := by
  have E:=congrArg (fun A:PairOp=>basis.coord v (A (basis u)))
    (integrated_uniform_phase (fun _=>2) (fun _=>2))
  change basis.coord v (integratedH (degreePhase 2 (basis u)))=
    basis.coord v (degreePhase 2 (integratedH (basis u))) at E
  rw [degree_basis_phase,map_smul,map_smul] at E
  have H:=LinearMap.congr_fun (degree_coord 2 v) (integratedH (basis u))
  change basis.coord v (degreePhase 2 (integratedH (basis u)))=
    (2:ℂ)^degree v • basis.coord v (integratedH (basis u)) at H
  rw [H,smul_eq_mul,smul_eq_mul] at E
  by_contra N
  have J:=mul_right_cancel₀ N E
  have R:(2:ℝ)^degree u=(2:ℝ)^degree v:=by exact_mod_cast J
  exact D ((pow_right_injective₀ (by norm_num:0<(2:ℝ)) (by norm_num:(2:ℝ)≠1)) R)

def boundedSupport (D:ℕ) (x:PairFock) : Prop :=
  ∀o, D<degree o→basis.coord o x=0

theorem actual_degree_closed (D:ℕ) (x:PairFock) (h:boundedSupport D x) :
    boundedSupport D (integratedH x) := by
  intro v hv
  conv_lhs=>rw [←basis_expansion x]
  simp only [map_sum,map_smul,smul_eq_mul]
  apply sum_eq_zero
  intro u hu
  have H:(basis.repr x) u≠0:=Finsupp.mem_support_iff.mp hu
  have E:degree u≤D := by
    by_contra N
    exact H (h u (by omega))
  rw [integrated_degree_preserved u v (by omega),mul_zero]

#print axioms degreeFinite
#print axioms integrated_degree_preserved
#print axioms actual_degree_closed
end AdS5CFT4.SUSY.HarmonicPair
