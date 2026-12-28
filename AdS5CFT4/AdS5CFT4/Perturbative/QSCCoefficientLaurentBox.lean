import AdS5CFT4.Perturbative.QSCCoefficientBox
import AdS5CFT4.Perturbative.QSCParameterExactSelection

/-! The literal infinite Laurent coefficient box is a
genuine compact analytic trial family when the radius-R
majorant is summable. Truncating the coordinates
produces exactly the finite Laurent polynomial ansatz,
rather than a separate family of independent states. -/
noncomputable section
namespace AdS5CFT4.Perturbative.QSC.MixedQ
open Complex Set Filter Polynomial
open scoped PiCountable Topology

variable {glo ghi dlo dhi:ℝ}{M:ℕ  →  ℝ}

def coefficientLaurentBox(g0:0<glo)(d0:4<dlo)(d1:dhi<5)(R:ℝ)(R1:1<R)
    (S:Summable (fun n => M n*R^n)):AnalyticTrialFamily (KonishiCoeffBox glo ghi dlo dhi M):=
  infiniteLaurentFamily (fun p => p.g) (fun p => p.d)
    coeff_box_g_cont coeff_box_d_cont (coeff_box_g_pos g0) (coeff_box_d_low d0) (coeff_box_d_high d1)
    R R1 (fun p a n => p.c a n) coeff_box_c_cont M coeff_box_c_bound S

theorem coeff_trunc_actual_sum(N:∀n,0≤M n)(L:ℕ)(p:KonishiCoeffBox glo ghi dlo dhi M)(a:Fin 4)(w:ℂ):
    (∑'n,(coeffTruncate N L p).c a n*w^n)=∑n∈Finset.range L,p.c a n*w^n:=by
  rw [tsum_eq_sum (s:=Finset.range L)]
  · apply Finset.sum_congr rfl
    intro n H
    rw [coeff_truncate_c,if_pos (Finset.mem_range.mp H)]
  · intro n H
    rw [coeff_truncate_c,if_neg (fun J => H (Finset.mem_range.mpr J)),zero_mul]

theorem coeff_trunc_laurent(N:∀n,0≤M n)(L:ℕ)(p:KonishiCoeffBox glo ghi dlo dhi M)(a:Fin 4)(w:ℂ):
    actualInfiniteLaurent (coeffTruncate N L p).g (coeffTruncate N L p).d ((coeffTruncate N L p).c a) a w=
      trialLaurent p.g p.d (fun a => boundedTrialPolynomial L (fun j => p.c a j)) a w:=by
  unfold actualInfiniteLaurent trialLaurent
  rw [coeff_truncate_g,coeff_truncate_d,coeff_trunc_actual_sum,bounded_trial_eval,Finset.sum_fin_eq_sum_range]
  congr 2
  apply Finset.sum_congr rfl
  intro i I0
  rw [dif_pos (Finset.mem_range.mp I0)]

theorem coeff_box_family_exists(g0:0<glo)(d0:4<dlo)(d1:dhi<5)(R:ℝ)(R1:1<R)
    (S:Summable (fun n => M n*R^n)):
    Nonempty (ContinuousAnalyticTrials (coefficientLaurentBox (ghi:=ghi) g0 d0 d1 R R1 S)):=
  analytic_trial_family_exists _

theorem coeff_truncate_exact_subset(N:∀n,0≤M n)(L K:ℕ)(H:L≤K)(p:KonishiCoeffBox glo ghi dlo dhi M):
    coeffTruncate N K (coeffTruncate N L p)=coeffTruncate N L p:=by
  apply Prod.ext
  · rfl
  · apply Prod.ext
    · rfl
    · funext j
      change (if j.2<K then (if j.2<L then p.2.2 j else zeroCoeff M N j) else zeroCoeff M N j)=
        (if j.2<L then p.2.2 j else zeroCoeff M N j)
      by_cases J:j.2<L
      · simp [J,J.trans_le H]
      · simp [J]

#print axioms coeff_trunc_laurent
#print axioms coeff_box_family_exists
#print axioms coeff_truncate_exact_subset
end AdS5CFT4.Perturbative.QSC.MixedQ
