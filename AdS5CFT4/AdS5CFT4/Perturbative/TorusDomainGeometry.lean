import Mathlib.NumberTheory.Modular
import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-! Actual SL₂(ℤ) moduli representative for the world-sheet
torus, not a new axio-dilaton ansatz. Reuse the checked modular
orbit geometry of Mathlib and transform its invariant area
to literal real coordinate slices for integration. -/
noncomputable section
namespace AdS5CFT4.Perturbative.Torus
open Real MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups Modular NNReal ENNReal

theorem domain_cover(z:ℍ):∃g:SL(2,ℤ),g • z∈ModularGroup.fd:=
  ModularGroup.exists_smul_mem_fd z

theorem domain_interior_unique(z:ℍ)(g:SL(2,ℤ))
    (h:z∈ModularGroup.fdo)(hg:g • z∈ModularGroup.fd):g=1∨g= -1:=
  ModularGroup.eq_one_or_neg_one_of_mem_fdo_mem_fd h hg

def base : Set ℝ:=Icc (-(1/2):ℝ) (1/2)
def height(x:ℝ):ℝ:=sqrt (1-x^2)
def region : Set (ℝ×ℝ):={p|p.1∈base ∧ height p.1≤p.2}
def imWeight(y:ℝ):ℝ≥0∞:=((1/‖y‖₊)^2:ℝ≥0)

theorem base_height_pos{x:ℝ}(hx:x∈base):0<height x:=by
  have h:|x|≤1/2:=abs_le.mpr hx
  have J:=sq_abs x
  have H:=sq_nonneg (1/2-|x|)
  unfold height
  apply sqrt_pos.mpr
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0≤1/2+|x| by positivity)]

theorem image_fd:
    Complex.measurableEquivRealProd '' ((fun z:ℍ=>(z:ℂ)) '' ModularGroup.fd)=region:=by
  ext p
  constructor
  · rintro ⟨w,⟨z,hz,rfl⟩,rfl⟩
    change 1≤Complex.normSq (z:ℂ) ∧ |z.re|≤1/2 at hz
    change z.re∈base ∧ height z.re≤z.im
    have X:z.re∈base:=abs_le.mp hz.2
    refine ⟨X,?_⟩
    have P:0<height z.re:=base_height_pos X
    have A:1-z.re^2≤z.im^2:=by
      rw [Complex.normSq_apply] at hz
      have H0:1≤z.re*z.re+z.im*z.im:=hz.1
      nlinarith [H0]
    have B:(height z.re)^2=1-z.re^2:=by
      unfold height
      have P':0≤1-z.re^2:=by
        have := base_height_pos X
        unfold height at this
        exact (Real.sqrt_pos.mp this).le
      exact sq_sqrt P'
    nlinarith [z.im_pos]
  · intro hp
    have H:p.1∈base ∧ height p.1≤p.2:=hp
    have P:0<height p.1:=base_height_pos H.1
    have Y:0<p.2:=P.trans_le H.2
    let z:ℍ:=⟨⟨p.1,p.2⟩,Y⟩
    have M:Complex.measurableEquivRealProd (z:ℂ)=p:=by
      rcases p with ⟨x,y⟩
      rfl
    refine ⟨(z:ℂ),⟨z,?_,rfl⟩,M⟩
    change 1≤Complex.normSq (z:ℂ) ∧ |z.re|≤1/2
    change 1≤p.1*p.1+p.2*p.2 ∧ |p.1|≤1/2
    refine ⟨?_,abs_le.mpr H.1⟩
    have P':0≤1-p.1^2:=Real.sqrt_pos.mp P |>.le
    have S:height p.1^2=1-p.1^2:=sq_sqrt P'
    nlinarith [mul_nonneg (sub_nonneg.mpr H.2) (show 0≤p.2+height p.1 by positivity)]

theorem region_measurable:MeasurableSet region:=by
  have H:Measurable height:=by unfold height;fun_prop
  exact (measurable_fst measurableSet_Icc).inter (measurableSet_le (H.comp measurable_fst) measurable_snd)

theorem fd_actual_area:
    (volume:Measure ℍ) ModularGroup.fd=∫⁻ p:ℝ×ℝ in region,imWeight p.2:=by
  rw [UpperHalfPlane.volume_eq_lintegral]
  have H:=Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_emb
    Complex.measurableEquivRealProd.measurableEmbedding (fun p:ℝ×ℝ=>imWeight p.2)
    ((fun z:ℍ=>(z:ℂ)) '' ModularGroup.fd)
  rw [image_fd] at H
  exact H

theorem height_integral(h:ℝ)(hh:0<h):
    ∫⁻ y in Ici h,imWeight y=ENNReal.ofReal (1/h):=by
  rw [←setLIntegral_congr Ioi_ae_eq_Ici]
  have H:∀y∈Ioi h,imWeight y=ENNReal.ofReal (y^(-2:ℝ)):=by
    intro y hy
    have Y:0<y:=hh.trans hy
    unfold imWeight
    rw [ENNReal.ofReal_eq_coe_nnreal (rpow_nonneg Y.le _)]
    congr 1
    apply NNReal.eq
    simp [Real.norm_eq_abs,abs_of_nonneg Y.le,Real.rpow_neg Y.le,Real.rpow_natCast,one_div]
  rw [setLIntegral_congr_fun measurableSet_Ioi H,
    ←ofReal_integral_eq_lintegral_ofReal (integrableOn_Ioi_rpow_of_lt (by norm_num) hh)
      (by filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioi (a:=h))] with y hy
          exact rpow_nonneg (hh.trans hy).le _)] 
  rw [integral_Ioi_rpow_of_lt (by norm_num) hh]
  norm_num [Real.rpow_neg hh.le,Real.rpow_one,one_div]
#print axioms image_fd
#print axioms fd_actual_area
#print axioms height_integral
end AdS5CFT4.Perturbative.Torus
