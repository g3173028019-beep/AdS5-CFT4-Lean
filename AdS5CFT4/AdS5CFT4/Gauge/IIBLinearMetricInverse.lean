import Mathlib.Topology.Instances.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic
/-! Genuine derivative of an arbitrary finite-matrix inverse along a
regular differentiable family. The proof uses the exact two-inverse
resolvent relation plus local determinant nonvanishing, so it
generalizes the previously checked 4×4 graviton jet without
specializing all indices or assuming formal inverse coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBLinear
open Matrix Real Filter
open scoped Topology BigOperators

variable {ι:Type*}[Fintype ι][DecidableEq ι]
abbrev Mat (ι:Type*):=Matrix ι ι ℝ

theorem resolvent {A G:Mat ι}(ha:A.det≠0)(hg:G.det≠0):
    A⁻¹-G⁻¹= -G⁻¹*(A-G)*A⁻¹:=by
  symm
  calc
    -G⁻¹*(A-G)*A⁻¹= -(G⁻¹*(A*A⁻¹))+(G⁻¹*G)*A⁻¹:=by noncomm_ring
    _=A⁻¹-G⁻¹:=by
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hg),mul_one,one_mul]
      abel

def EntryJet (A:ℝ→Mat ι)(D:Mat ι)(x:ℝ):Prop:=
  ∀i j,HasDerivAt (fun t=>A t i j) (D i j) x

theorem actual_inverse_derivative {A:ℝ→Mat ι}{D:Mat ι}{x:ℝ}
    (h:EntryJet A D x)(hn:(A x).det≠0):
    EntryJet (fun t=>(A t)⁻¹) (-(A x)⁻¹*D*(A x)⁻¹) x:=by
  have baseC:ContinuousAt A x:=continuousAt_pi.mpr (fun i=>continuousAt_pi.mpr
    (fun j=>(h i j).continuousAt))
  have C:ContinuousAt (fun t:ℝ=>A (x+t)) 0:=by
    exact baseC.comp_of_eq (continuousAt_const.add continuousAt_id) (by simp)
  have detC:ContinuousAt (fun t:ℝ=>(A (x+t)).det) 0:=
    continuous_id.matrix_det.continuousAt.comp C
  have N:∀ᶠ t:ℝ in 𝓝 0,(A (x+t)).det≠0:=
    detC.eventually_ne (by simpa using hn)
  have I0:ContinuousAt (Inv.inv:Mat ι→Mat ι) (A x):=continuousAt_matrix_inv _ (by
    rw [Ring.inverse_eq_inv'];exact continuousAt_inv₀ hn)
  have I:ContinuousAt (fun t:ℝ=>(A (x+t))⁻¹) 0:=I0.comp_of_eq C (by simp)
  have V: Tendsto (fun t:ℝ=>(A (x+t))⁻¹) (𝓝[≠] 0) (𝓝 ((A x)⁻¹)):=by
    simpa only [add_zero] using I.tendsto.mono_left (nhdsWithin_le_nhds (s:={(0:ℝ)}ᶜ))
  let Q:=fun t:ℝ=>t⁻¹•(A (x+t)-A x)
  have T:Tendsto Q (𝓝[≠] 0) (𝓝 D):=by
    apply tendsto_pi_nhds.mpr;intro i
    apply tendsto_pi_nhds.mpr;intro j
    simpa only [Q,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul] using (h i j).tendsto_slope_zero
  have U:Tendsto (fun t:ℝ=>-(A x)⁻¹*Q t*(A (x+t))⁻¹) (𝓝[≠] 0)
      (𝓝 (-(A x)⁻¹*D*(A x)⁻¹)):=((tendsto_const_nhds.mul T).mul V)
  intro i j
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have W:=tendsto_pi_nhds.mp (tendsto_pi_nhds.mp U i) j
  apply W.congr'
  filter_upwards [N.filter_mono nhdsWithin_le_nhds] with t ht
  have R: t⁻¹•((A (x+t))⁻¹-(A x)⁻¹)=-(A x)⁻¹*Q t*(A (x+t))⁻¹:=by
    unfold Q
    rw [resolvent ht hn,Matrix.mul_smul,Matrix.smul_mul]
  exact congrArg (fun M:Mat ι=>M i j) R |>.symm

/-- Exact linear perturbation, a common special case in local metric
jets used by the IIB Palatini variation. -/
theorem actual_metric_jet (G H:Mat ι)(gn:G.det≠0):
    EntryJet (fun t:ℝ=>(G+t•H)⁻¹) (-G⁻¹*H*G⁻¹) 0:=by
  have J:EntryJet (fun t:ℝ=>G+t•H) H 0:=by
    intro i j
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,one_mul] using
      ((hasDerivAt_id' (0:ℝ)).mul_const (H i j)).const_add (G i j)
  have U:=actual_inverse_derivative J (by simpa using gn)
  simpa only [zero_smul,add_zero] using U

#print axioms actual_inverse_derivative
#print axioms actual_metric_jet
end AdS5CFT4.Gauge.IIBLinear
