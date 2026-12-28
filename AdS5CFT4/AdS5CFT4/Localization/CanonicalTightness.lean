import AdS5CFT4.Localization.CanonicalObservable
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.MetricSpace.UniformConvergence

/-! # Equicontinuity and tightness of physical chemical potentials
Finite-N saddle extraction cannot be justified by evaluating only a
fixed chemical potential. All the finite profiles are 1-Lipschitz and
their two tails are bounded below by the empty/determinant characters. -/
open Real Set Filter MeasureTheory Finset
open scoped Topology BigOperators
noncomputable section
namespace AdS5CFT4.Localization.CanonicalObservable
open FermiSpectrum ExteriorWilson

def continuum (u ν z : ℝ) := target u (logTest (exp z))-ν*z
def level (u ν : ℝ) := sInf (Set.range (continuum u ν))

theorem limiting {u ν : ℝ} (hu : 0≤u) (k : ℕ → ℕ)
    (frac : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 ν)) (z : ℝ) :
    Tendsto (fun N ↦ potential N (k N) u z) atTop (𝓝 (continuum u ν z)) :=
  (annealed_grand_limit hu (exp_pos z).le).sub (frac.mul_const z)

theorem fraction_bounds {N k : ℕ} (h : k≤N) : 0≤filling N k ∧ filling N k≤1 := by
  unfold filling;exact ⟨by positivity,div_le_one_of_le₀ (by exact_mod_cast h) (Nat.cast_nonneg _)⟩

theorem secant (a : ℝ) (ha : 0≤a) {x z : ℝ} (h : x≤z) :
    0≤logTest (exp z) a-logTest (exp x) a ∧ logTest (exp z) a-logTest (exp x) a≤z-x := by
  have px : 0<1+exp x*a := by positivity
  have pz : 0<1+exp z*a := by positivity
  have lo := log_le_log px (show 1+exp x*a≤1+exp z*a by linarith [mul_le_mul_of_nonneg_right (exp_le_exp.2 h) ha])
  have e : (1+exp x*a)*exp (z-x)=exp (z-x)+exp z*a := by
    rw [add_mul,one_mul,mul_right_comm (exp x),←exp_add];congr 3 <;> ring
  have up : 1+exp z*a≤(1+exp x*a)*exp (z-x) := by
    rw [e];linarith [one_le_exp (sub_nonneg.mpr h)]
  have upper := log_le_log pz up
  rw [log_mul px.ne' (exp_pos _).ne',log_exp] at upper
  unfold logTest;constructor <;> linarith

theorem incremental (N : ℕ) (t : ℝ) {x z : ℝ} (h : x≤z) :
    0≤annealed N t (exp z)-annealed N t (exp x) ∧
      annealed N t (exp z)-annealed N t (exp x)≤(N:ℝ)*(z-x) := by
  rw [annealed_sum N t (exp_pos z).le,annealed_sum N t (exp_pos x).le,←sum_sub_distrib]
  refine ⟨sum_nonneg (fun j _ ↦ (secant _ (eig_nonneg N t j) h).1),?_⟩
  exact (sum_le_sum (g:=fun _ ↦ z-x) (fun j _ ↦ (secant _ (eig_nonneg N t j) h).2)).trans_eq (by simp;ring)

theorem lip {N k : ℕ} (hk : k≤N) (u : ℝ) : LipschitzWith 1 (potential N k u) := by
  apply LipschitzWith.of_dist_le_mul
  intro x z
  simp only [NNReal.coe_one,one_mul,Real.dist_eq]
  wlog hx : x≤z generalizing x z
  · rw [abs_sub_comm,abs_sub_comm x];exact this z x (le_of_not_ge hx)
  obtain ⟨a,b⟩ := incremental N (orbit N u) hx
  by_cases hn : N=0
  · subst N;simp [potential,filling]
  have n : 0<(N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hn
  have lo := div_nonneg a n.le
  have up := (div_le_iff₀ n).mpr (b.trans_eq (mul_comm ..))
  rw [sub_div] at lo up
  have frac := fraction_bounds hk
  have f0 := mul_nonneg frac.1 (sub_nonneg.mpr hx)
  have f1 := mul_le_mul_of_nonneg_right frac.2 (sub_nonneg.mpr hx)
  unfold potential;rw [abs_of_nonpos (sub_nonpos.mpr hx),abs_le];constructor <;> nlinarith

theorem coercive {N k : ℕ} (hN : 0<N) (u z : ℝ) :
    -filling N k*z≤potential N k u z ∧ (1-filling N k)*z≤potential N k u z := by
  let t := orbit N u
  have n : 0<(N:ℝ) := by exact_mod_cast hN
  have pos : 0≤annealed N t (exp z) := by
    rw [annealed_sum N t (exp_pos _).le]
    apply sum_nonneg;intro i _;exact (logTest_bounds (exp_pos _).le (eig_nonneg N t i)).1
  have T := log_term (N:=N) (k:=N) le_rfl t z
  have L := log_nonneg (top_one_le hN t)
  have le : z≤annealed N t (exp z)/N := (le_div_iff₀ n).mpr (by linarith only [T,L,mul_comm (N:ℝ) z])
  change _≤annealed N t (exp z)/N-filling N k*z ∧ _≤annealed N t (exp z)/N-filling N k*z
  constructor <;> nlinarith [div_nonneg pos n.le]

theorem nonnegative {N k : ℕ} (hN : 0<N) (hk : k≤N) (u z : ℝ) : 0≤potential N k u z := by
  have co := coercive (k:=k) hN u z
  have f := fraction_bounds hk
  by_cases h : 0≤z
  · exact (mul_nonneg (sub_nonneg.mpr f.2) h).trans co.2
  · exact (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr f.1) (le_of_not_ge h)).trans co.1

theorem compact_limit {u ν : ℝ} (hu : 0≤u) (k : ℕ → ℕ) (hk : ∀ N,k N≤N)
    (frac : Tendsto (fun N ↦ filling N (k N)) atTop (𝓝 ν)) (R : ℝ) :
    TendstoUniformlyOn (fun N ↦ potential N (k N) u) (continuum u ν) atTop (Set.Icc (-R) R) := by
  let I := Set.Icc (-R) R
  let F := fun N (x : I) ↦ potential N (k N) u x
  let G := fun x : I ↦ continuum u ν x
  have eql : Equicontinuous F :=
    (LipschitzWith.uniformEquicontinuous F 1 (fun N ↦ fun x y ↦ (lip (hk N) u) x.val y.val)).equicontinuous
  have point : Tendsto F atTop (𝓝 G) := tendsto_pi_nhds.mpr (fun x ↦ limiting hu k frac x)
  have H := (eql.tendsto_uniformFun_iff_pi atTop G).mpr point
  have W := UniformFun.tendsto_iff_tendstoUniformly.mp H
  exact tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.mpr W

#print axioms compact_limit
end AdS5CFT4.Localization.CanonicalObservable
