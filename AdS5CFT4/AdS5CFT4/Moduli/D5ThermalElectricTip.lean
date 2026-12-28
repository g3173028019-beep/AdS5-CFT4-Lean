import AdS5CFT4.Moduli.D5ThermalWrapped
import AdS5CFT4.Moduli.D3PolyakovFrame
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
/-! The selected D5 thermal fixed-displacement electric saddle
is smooth through the Euclidean cigar. The dimensionful
two-form 2πα' F is analytically continued to imaginary electric
flux, and admits an explicitly smooth gauge potential on the
actual Cartesian disk; its 2×2 DBI block remains nondegenerate
for all interior latitudes. No magnetic or string sources at
the tip are inserted by hand. -/
noncomputable section
namespace AdS5CFT4.Moduli.D5Thermal
open Matrix Polyakov Set
open scoped ContDiff

def basis(i:Fin 2):V2:=Pi.single i 1
def cigarGram(L H:ℝ)(x:V2):Matrix (Fin 2) (Fin 2) ℝ:=
    fun i j=>tensor L H x (basis i) (basis j)

theorem actual_cigar_volume{L H:ℝ}(Lp:0<L)(Hp:0<H)(x:V2):
    (cigarGram L H x).det=1:=by
  have E:=cigar_identity Lp Hp (normSq_nonneg x)
  have A:0<a L H (normSq x):=physical_a_pos Lp Hp (normSq_nonneg x)
  rw [Matrix.det_fin_two]
  simp [cigarGram,tensor,dot,basis,Pi.single_apply]
  have H:a L H (normSq x)*(a L H (normSq x)+(normSq x)*d L H (normSq x))=1:=by
    rw [E,mul_inv_cancel₀ A.ne']
  unfold normSq dot at H ⊢
  linear_combination H

def electricEuclid(e:ℝ):Matrix (Fin 2) (Fin 2) ℂ:=
    !![0,Complex.I*(e:ℂ);-Complex.I*(e:ℂ),0]
def euclidDBI(L H e:ℝ)(x:V2):Matrix (Fin 2) (Fin 2) ℂ:=
    (cigarGram L H x).map (fun a:ℝ=>(a:ℂ))+electricEuclid e

theorem actual_electric_cigar_det{L H:ℝ}(Lp:0<L)(Hp:0<H)(e:ℝ)(x:V2):
    (euclidDBI L H e x).det=(1-e^2:ℝ):=by
  have S:(cigarGram L H x) 0 1=(cigarGram L H x) 1 0:=by
    unfold cigarGram tensor
    unfold dot
    ring
  have D:=actual_cigar_volume Lp Hp x
  rw [Matrix.det_fin_two] at D
  have D':((cigarGram L H x 0 0:ℝ):ℂ)*(cigarGram L H x 1 1:ℝ)-
    (cigarGram L H x 0 1:ℝ)*(cigarGram L H x 1 0:ℝ)=1:=by exact_mod_cast D
  rw [euclidDBI,Matrix.det_fin_two]
  simp [electricEuclid]
  rw [S] at D' ⊢
  push_cast
  ring_nf at D' ⊢
  rw [Complex.I_sq]
  linear_combination D'

theorem interior_latitude_nonsingular{L H θ:ℝ}(Lp:0<L)(Hp:0<H)(T:θ∈Ioo (0:ℝ) Real.pi)(x:V2):
    (euclidDBI L H (Real.cos θ) x).det=((Real.sin θ)^2:ℝ) ∧ 0<(Real.sin θ)^2:=by
  rw [actual_electric_cigar_det Lp Hp]
  exact ⟨by exact_mod_cast (show 1-Real.cos θ^2=Real.sin θ^2 by nlinarith [Real.sin_sq_add_cos_sq θ]),
    sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi T.1 T.2)⟩

/-- The smooth scaled gauge potential A=(i e/2)(x dy-y dx). -/
def gaugeA(e:ℝ)(x:V2)(i:Fin 2):ℂ:=
    if i=0 then -(Complex.I*(e:ℂ)/2)*(x 1:ℂ) else (Complex.I*(e:ℂ)/2)*(x 0:ℂ)

theorem gaugeA_center(e:ℝ)(i:Fin 2):gaugeA e 0 i=0:=by fin_cases i <;>simp [gaugeA]

theorem gaugeA_smooth(e:ℝ)(i:Fin 2):
    ContDiff ℝ ∞ (fun x:V2=>gaugeA e x i):=by
  have Q(j:Fin 2):ContDiff ℝ ∞ (fun x:V2=>(x j:ℂ)):=by
    let P:V2→L[ℝ]ℂ:=Complex.ofRealCLM.comp (ContinuousLinearMap.proj j)
    exact P.contDiff
  by_cases h:i=0
  · simp only [gaugeA,h,ite_true]
    exact contDiff_const.mul (Q 1)
  · simp only [gaugeA,h,ite_false]
    exact contDiff_const.mul (Q 0)

theorem actual_electric_dx(e:ℝ)(x:V2):
    HasDerivAt (fun t:ℝ=>gaugeA e (x+t • basis 0) 1) (Complex.I*(e:ℂ)/2) 0:=by
  have H:=(((hasDerivAt_id (0:ℝ)).const_add (x 0)).ofReal_comp).const_mul (Complex.I*(e:ℂ)/2)
  convert H using 1
  · funext t
    simp [gaugeA,basis]
  · simp

theorem actual_electric_dy(e:ℝ)(x:V2):
    HasDerivAt (fun t:ℝ=>gaugeA e (x+t • basis 1) 0) (-(Complex.I*(e:ℂ)/2)) 0:=by
  have H:=(((hasDerivAt_id (0:ℝ)).const_add (x 1)).ofReal_comp).const_mul (-(Complex.I*(e:ℂ)/2))
  convert H using 1
  · funext t
    simp [gaugeA,basis]
  · simp

theorem actual_electric_curv(e:ℝ)(x:V2):
    deriv (fun t:ℝ=>gaugeA e (x+t • basis 0) 1) 0-
      deriv (fun t:ℝ=>gaugeA e (x+t • basis 1) 0) 0=Complex.I*(e:ℂ):=by
  rw [(actual_electric_dx e x).deriv,(actual_electric_dy e x).deriv]
  ring

theorem actual_polar_gaugeA(e ρ θ:ℝ):
    gaugeA e (point ρ θ) 0*(angular ρ θ 0:ℂ)+
      gaugeA e (point ρ θ) 1*(angular ρ θ 1:ℂ)=
      Complex.I*(e:ℂ)*(ρ:ℂ)^2/2:=by
  simp [gaugeA,point,radial,angular]
  push_cast
  have S:=Complex.sin_sq_add_cos_sq (θ:ℂ)
  linear_combination Complex.I*(e:ℂ)*(ρ:ℂ)^2/2*S

#print axioms actual_cigar_volume
#print axioms interior_latitude_nonsingular
#print axioms gaugeA_smooth
#print axioms actual_electric_curv
#print axioms actual_polar_gaugeA
end AdS5CFT4.Moduli.D5Thermal
