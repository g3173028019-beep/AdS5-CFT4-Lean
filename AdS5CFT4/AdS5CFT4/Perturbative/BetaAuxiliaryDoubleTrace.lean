import AdS5CFT4.Perturbative.BetaLengthTwoChannel

/-! Integrating out a traceless auxiliary F field retains the squared
projection, not just the unprojected squared q-commutator. Its exact
color contraction contains the physical double-trace subtraction of
arXiv:1312.2959 (7), even before the planar limit. -/
noncomputable section
namespace AdS5CFT4.Perturbative.BetaFinite
open Matrix
open AdjointBox (M K)
open scoped ComplexConjugate BigOperators
set_option linter.unusedSimpArgs false
variable {N : ℕ}

theorem projection_energy (F : M N) (hN : 0<N) :
    hs2 (mproj F) = hs2 F-conj F.trace*F.trace/(N:ℂ) := by
  have hn : (N:ℂ)≠0:=by exact_mod_cast hN.ne'
  simp only [hs2,mproj,Matrix.conjTranspose_sub,Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.one_mul,Matrix.mul_one,Matrix.trace_sub,Matrix.trace_smul,
    smul_eq_mul,Matrix.trace_conjTranspose,Matrix.trace_one,Fintype.card_fin,
    map_div,map_natCast]
  simp only [←starRingEnd_apply,map_sub,map_mul,map_div,map_natCast,map_one]
  field_simp
  ring

theorem F_trace (q : ℂ) (X Y : M N) :
    (AdS5CFT4.Localization.BetaSuperpotential.FZ q X Y).trace =
      (1-q)*(X*Y).trace := by
  simp only [AdS5CFT4.Localization.BetaSuperpotential.FZ,Matrix.trace_sub,
    Matrix.trace_smul,smul_eq_mul,Matrix.trace_mul_comm Y X]
  ring

theorem actual_double_trace_action (q : ℂ) (X Y : M N) (hN : 0<N) :
    hs2 (mproj (AdS5CFT4.Localization.BetaSuperpotential.FZ q X Y)) =
      hs2 (AdS5CFT4.Localization.BetaSuperpotential.FZ q X Y) -
      (conj (1-q)*(1-q)/(N:ℂ))*(conj (X*Y).trace*(X*Y).trace) := by
  rw [projection_energy _ hN,F_trace,map_mul]
  ring

/-- Actual covariance entry in the projected free Cartesian color frame. -/
theorem frame_entry (i j k l : Fin N) :
    proj N (k,l) (i,j)=mproj (unit i j) k l := by
  rw [projected_unit]
  by_cases a : i=j <;> by_cases b : k=l <;>
    simp [proj,center,d,vec,Matrix.one_apply,Matrix.vecMulVec_apply,Matrix.smul_apply,
      smul_eq_mul,Matrix.sub_apply,Prod.mk.injEq,a,b,eq_comm]

theorem frame_reverse (i j k l : Fin N) :
    mproj (unit j i) l k=conj (mproj (unit i j) k l) := by
  rw [projected_unit,projected_unit]
  by_cases a : i=k <;> by_cases b : j=l <;> by_cases c : i=j <;> by_cases d' : k=l <;>
    simp [a,b,c,d',eq_comm] <;> split_ifs <;> simp

/-- Four sums of the literal two independent flavor Wick contractions of
Tr(XY) agree with the squared physical color projector. -/
def pairWick (N : ℕ) : ℂ :=
  ∑ ij : Fin N × Fin N, ∑ kl : Fin N × Fin N,
    mproj (unit ij.1 ij.2) kl.1 kl.2 * mproj (unit ij.2 ij.1) kl.2 kl.1

theorem actual_pair_wick (N : ℕ) : pairWick N=hs2 (proj N) := by
  unfold pairWick hs2
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.conjTranspose_apply]
  apply Finset.sum_congr rfl
  intro ij _
  apply Finset.sum_congr rfl
  intro kl _
  obtain ⟨i,j⟩:=ij
  obtain ⟨k,l⟩:=kl
  rw [frame_entry i j k l,frame_reverse i j k l]
  exact mul_comm _ _

theorem physical_pair_gram (hN : 0<N) : hs2 (proj N)=((N:ℂ)^2-1) := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast hN.ne'
  rw [hs2,proj_dagger,proj_square hN]
  simp [proj,center,Matrix.trace_sub,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_prod,Fintype.card_fin,Matrix.trace_vecMulVec,d_norm,smul_eq_mul,hn,pow_two]

theorem unprojected_s_strength (q : ℂ) (hN : 0<N) :
    hs2 (twoSiteSource (N:=N) q) =
      (N:ℂ)*((N:ℂ)-1/(N:ℂ))^2*(conj (1-q)*(1-q)) := by
  rw [exact_s_channel q hN]
  simp only [hs2,Matrix.conjTranspose_smul,Matrix.conjTranspose_one,
    Matrix.smul_mul,Matrix.mul_smul,Matrix.one_mul,Matrix.trace_smul,Matrix.trace_one,
    Fintype.card_fin,smul_eq_mul,map_mul,map_sub,map_div,map_one,map_natCast]
  have C : star ((1-q)*((N:ℂ)-1/(N:ℂ))) =
      conj (1-q)*((N:ℂ)-1/(N:ℂ)) := by
    change conj ((1-q)*((N:ℂ)-1/(N:ℂ)))=_
    rw [map_mul]
    congr 1
    simp
  rw [C]
  simp only [map_sub,map_one]
  ring

/-- A nominally 1/N double trace can cancel an entire O(N) unprojected
length-two color coefficient: divide its source norm by the actual free
external trace-pair norm and compare at fixed 't Hooft coupling. -/
theorem finite_length_two_ratio (q : ℂ) (hN : 2≤N) :
    hs2 (twoSiteSource (N:=N) q) / pairWick N / (N:ℂ) =
      (1-1/(N:ℂ)^2)*(conj (1-q)*(1-q)) := by
  have hn : (N:ℂ)≠0 := by exact_mod_cast (by omega : N≠0)
  have hs : (N:ℂ)^2-1≠0 := by
    have H : (2:ℝ)≤N := by exact_mod_cast hN
    have R : (N:ℝ)^2-1≠0 := by nlinarith
    exact_mod_cast R
  rw [actual_pair_wick,unprojected_s_strength q (by omega),physical_pair_gram (by omega)]
  field_simp <;> ring

#print axioms actual_double_trace_action
#print axioms actual_pair_wick
#print axioms physical_pair_gram
#print axioms finite_length_two_ratio
end AdS5CFT4.Perturbative.BetaFinite
