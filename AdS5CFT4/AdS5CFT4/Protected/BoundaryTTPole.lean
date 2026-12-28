import AdS5CFT4.Protected.BoundaryTTMixed
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Real Euclidean nonzero poles of the selected TT mixed
quadratic kernel. Unlike the photon Landau logarithm, local EH
makes the inverse coefficient ρ+Cq²log(q/Λ). Its negative dip
has an exact minimum; below/at/above threshold there are two,
one tangent, or no positive real Euclidean roots. This is not
an all-Lorentzian ghost/stability claim; complex roots and
other gravitational sectors are outside this theorem. -/
noncomputable section
namespace AdS5CFT4.Protected.BoundaryTT
open Real Set Filter
open scoped Topology

def criticalMomentum(Λ:ℝ):ℝ:=Λ*exp (-(1/2:ℝ))
def criticalInverse(C Λ:ℝ):ℝ:=C*Λ^2/(2*exp 1)
lemma critical_pos{Λ:ℝ}(hΛ:0<Λ):0<criticalMomentum Λ:=by unfold criticalMomentum;positivity
lemma critical_lt{Λ:ℝ}(hΛ:0<Λ):criticalMomentum Λ<Λ:=by
  unfold criticalMomentum
  have H:exp (-(1/2:ℝ))<1:=by rw [←exp_zero];exact exp_lt_exp.mpr (by norm_num)
  nlinarith
lemma critical_log{Λ:ℝ}(hΛ:0<Λ):log (criticalMomentum Λ/Λ)= -(1/2:ℝ):=by
  unfold criticalMomentum
  rw [mul_div_cancel_left₀ _ hΛ.ne',log_exp]
lemma critical_square(Λ:ℝ):(criticalMomentum Λ)^2=Λ^2/exp 1:=by
  unfold criticalMomentum;rw [mul_pow,←exp_natCast_mul]
  norm_num [exp_neg,div_eq_mul_inv]
lemma actual_critical_value(ρ C:ℝ){Λ:ℝ}(hΛ:0<Λ):poleKernel ρ C Λ (criticalMomentum Λ)=ρ-criticalInverse C Λ:=by
  unfold poleKernel criticalInverse
  rw [critical_log hΛ,critical_square]
  field_simp [exp_ne_zero];ring

theorem actual_pole_derivative(ρ C Λ q:ℝ)(hΛ:0<Λ)(hq:0<q):
    HasDerivAt (poleKernel ρ C Λ) (C*q*(2*log (q/Λ)+1)) q:=by
  have L:HasDerivAt (fun x:ℝ=>log (x/Λ)) (1/q) q:=by
    convert ((hasDerivAt_id q).div_const Λ).log (div_pos hq hΛ).ne' using 1
    · rfl
    · simp only [id_eq];field_simp [hΛ.ne',hq.ne']
  convert (((hasDerivAt_pow 2 q).mul L).const_mul C).const_add ρ using 1
  · funext t;simp [poleKernel,Pi.mul_apply];ring
  · field_simp [hq.ne'];ring
lemma derivative_below(ρ C Λ q:ℝ)(hC:0<C)(hΛ:0<Λ)(hq:0<q)(hqc:q<criticalMomentum Λ):
    deriv (poleKernel ρ C Λ) q<0:=by
  rw [(actual_pole_derivative ρ C Λ q hΛ hq).deriv]
  have J:q/Λ<exp (-(1/2:ℝ)):=(div_lt_iff₀ hΛ).mpr (by unfold criticalMomentum at hqc;simpa [mul_comm] using hqc)
  have K:=log_lt_log (div_pos hq hΛ) J
  rw [log_exp] at K
  exact mul_neg_of_pos_of_neg (mul_pos hC hq) (by linarith)
lemma derivative_above(ρ C Λ q:ℝ)(hC:0<C)(hΛ:0<Λ)(hq:criticalMomentum Λ<q):
    0<deriv (poleKernel ρ C Λ) q:=by
  have Q:=lt_trans (critical_pos hΛ) hq
  rw [(actual_pole_derivative ρ C Λ q hΛ Q).deriv]
  have J:exp (-(1/2:ℝ))<q/Λ:=(lt_div_iff₀ hΛ).mpr (by unfold criticalMomentum at hq;simpa [mul_comm] using hq)
  have K:=log_lt_log (exp_pos _) J
  rw [log_exp] at K
  exact mul_pos (mul_pos hC Q) (by linarith)
lemma pole_cont(ρ C Λ:ℝ)(hΛ:0<Λ):ContinuousOn (poleKernel ρ C Λ) (Ioi 0):=by
  intro q hq;exact (actual_pole_derivative ρ C Λ q hΛ hq).continuousAt.continuousWithinAt
lemma pole_below_strict(ρ C Λ:ℝ)(hC:0<C)(hΛ:0<Λ):StrictAntiOn (poleKernel ρ C Λ) (Ioc 0 (criticalMomentum Λ)):=by
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _) ((pole_cont ρ C Λ hΛ).mono Ioc_subset_Ioi_self)
  intro q hq
  rw [interior_Ioc] at hq
  exact derivative_below ρ C Λ q hC hΛ hq.1 hq.2
lemma pole_above_strict(ρ C Λ:ℝ)(hC:0<C)(hΛ:0<Λ):StrictMonoOn (poleKernel ρ C Λ) (Ici (criticalMomentum Λ)):=by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) ((pole_cont ρ C Λ hΛ).mono (fun x hx=>lt_of_lt_of_le (critical_pos hΛ) hx))
  intro q hq
  rw [interior_Ici] at hq
  exact derivative_above ρ C Λ q hC hΛ hq

theorem actual_global_min(ρ C Λ q:ℝ)(hC:0<C)(hΛ:0<Λ)(hq:0<q):
    poleKernel ρ C Λ (criticalMomentum Λ)≤poleKernel ρ C Λ q:=by
  rcases lt_trichotomy q (criticalMomentum Λ) with A|A|A
  · exact ((pole_below_strict ρ C Λ hC hΛ) ⟨hq,A.le⟩ ⟨critical_pos hΛ,le_rfl⟩ A).le
  · rw [A]
  · exact ((pole_above_strict ρ C Λ hC hΛ) (show criticalMomentum Λ∈Ici (criticalMomentum Λ) from (by simp)) (show q∈Ici (criticalMomentum Λ) from A.le) A).le
lemma actual_global_min_unique(ρ C Λ q:ℝ)(hC:0<C)(hΛ:0<Λ)(hq:0<q):
    poleKernel ρ C Λ q=poleKernel ρ C Λ (criticalMomentum Λ)↔q=criticalMomentum Λ:=by
  constructor
  · intro H
    rcases lt_trichotomy q (criticalMomentum Λ) with A|A|A
    · have J:=(pole_below_strict ρ C Λ hC hΛ) ⟨hq,A.le⟩ ⟨critical_pos hΛ,le_rfl⟩ A
      rw [H] at J;exact (lt_irrefl _ J).elim
    · exact A
    · have J:=(pole_above_strict ρ C Λ hC hΛ) (show criticalMomentum Λ∈Ici (criticalMomentum Λ) from (by simp)) (show q∈Ici (criticalMomentum Λ) from A.le) A
      rw [H] at J;exact (lt_irrefl _ J).elim
  · rintro rfl;rfl

theorem no_positive_pole(ρ C Λ q:ℝ)(hC:0<C)(hΛ:0<Λ)(hq:0<q)(hρ:criticalInverse C Λ<ρ):
    0<poleKernel ρ C Λ q:=by
  have M:=actual_global_min ρ C Λ q hC hΛ hq
  rw [actual_critical_value ρ C hΛ] at M;linarith

theorem threshold_single_pole(C Λ q:ℝ)(hC:0<C)(hΛ:0<Λ)(hq:0<q):
    poleKernel (criticalInverse C Λ) C Λ q=0↔q=criticalMomentum Λ:=by
  have H:=actual_global_min_unique (criticalInverse C Λ) C Λ q hC hΛ hq
  rw [actual_critical_value _ _ hΛ,sub_self] at H;exact H

theorem actual_threshold_stationary(C Λ:ℝ)(hC:0<C)(hΛ:0<Λ):
    deriv (poleKernel (criticalInverse C Λ) C Λ) (criticalMomentum Λ)=0:=by
  rw [(actual_pole_derivative _ _ _ _ hΛ (critical_pos hΛ)).deriv,critical_log hΛ];ring
lemma pole_second_jet(ρ C Λ q:ℝ)(hΛ:0<Λ)(hq:0<q):
    HasDerivAt (fun x=>deriv (poleKernel ρ C Λ) x) (C*(2*log (q/Λ)+3)) q:=by
  have L:HasDerivAt (fun x:ℝ=>log (x/Λ)) (1/q) q:=by
    convert ((hasDerivAt_id q).div_const Λ).log (div_pos hq hΛ).ne' using 1
    · rfl
    · simp only [id_eq];field_simp [hΛ.ne',hq.ne']
  have H:HasDerivAt (fun x:ℝ=>C*x*(2*log (x/Λ)+1)) (C*(2*log (q/Λ)+3)) q:=by
    convert (((hasDerivAt_id q).const_mul C).mul ((L.const_mul 2).add_const 1)) using 1
    · rfl
    · simp only [id_eq];field_simp [hq.ne'];ring
  apply H.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hq] with r hr
  exact (actual_pole_derivative ρ C Λ r hΛ hr).deriv

theorem actual_threshold_second(C Λ:ℝ)(hC:0<C)(hΛ:0<Λ):
    deriv (fun q=>deriv (poleKernel (criticalInverse C Λ) C Λ) q) (criticalMomentum Λ)=2*C:=by
  rw [(pole_second_jet _ _ _ _ hΛ (critical_pos hΛ)).deriv,critical_log hΛ];ring
#print axioms actual_threshold_second
#print axioms actual_global_min
#print axioms actual_global_min_unique
#print axioms no_positive_pole
#print axioms threshold_single_pole
end AdS5CFT4.Protected.BoundaryTT
