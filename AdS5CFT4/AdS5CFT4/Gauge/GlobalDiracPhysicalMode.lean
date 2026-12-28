import AdS5CFT4.Gauge.GlobalDiracSeparation
import AdS5CFT4.Gauge.GlobalDiracBoundary
/-! Original covariant Dirac equation for the regular light IIB
dilatino branch. The radial function and both component
derivatives were independently verified; the angular S³ spin
harmonic eigen-equation is an explicit physical input. At τ=0
the true rescaled spinor's radial and temporal derivatives
match the original vielbein jet, and the original covariant
Dirac operator annihilates it. Time-translation gives the usual
e^{-iωτ} mode; no extra angular completeness claim. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalDirac.Regular
open Matrix Complex Real

def physicalPsi(L:ℝ)(neg:Bool)(l n:ℕ)(Y:TwoVector)(t ρ:ℝ):FourVector:=
    Complex.exp (-Complex.I*(frequency neg l n:ℂ)*(t:ℂ)) •
      spinPair ((weight L ρ:ℂ)*((originalMode neg l n ρ).1:ℂ))
        ((weight L ρ:ℂ)*((originalMode neg l n ρ).2:ℂ)) Y

theorem actual_time_jet(L:ℝ)(neg:Bool)(l n:ℕ)(Y:TwoVector)(ρ:ℝ)
    (i:AdS5CFT4.SUSY.SchurKK.Spin):
    HasDerivAt (fun t=>physicalPsi L neg l n Y t ρ i)
      (fieldJet L ρ (frequency neg l n)
        (originalMode neg l n ρ).1 (originalMode neg l n ρ).2
        (deriv (originalMode neg l n) ρ).1 (deriv (originalMode neg l n) ρ).2 Y
         (fun _=>0) 4 i) 0:=by
  let w:=frequency neg l n
  let u:=originalMode neg l n ρ
  let S:=weight L ρ
  have T:HasDerivAt (fun t:ℝ=>-(I*(w:ℂ))*(t:ℂ)) (-I*(w:ℂ)) 0:=by
    simpa using ((hasDerivAt_id' (0:ℝ)).ofReal_comp).const_mul (-(I*(w:ℂ)))
  rcases i with i|i
  · change HasDerivAt (fun t:ℝ=>Complex.exp (-I*(w:ℂ)*(t:ℂ))*((S:ℂ)*(u.1:ℂ)*Y i))
      (-I*(w:ℂ)*(S:ℂ)*(u.1:ℂ)*Y i) 0
    have H:=(T.cexp).mul_const ((S:ℂ)*(u.1:ℂ)*Y i)
    convert H using 1
    · funext t;ring_nf
    · simp only [ofReal_zero,mul_zero,Complex.exp_zero,one_mul];ring
  · change HasDerivAt (fun t:ℝ=>Complex.exp (-I*(w:ℂ)*(t:ℂ))*((S:ℂ)*(u.2:ℂ)*Y i))
      (-I*(w:ℂ)*(S:ℂ)*(u.2:ℂ)*Y i) 0
    have H:=(T.cexp).mul_const ((S:ℂ)*(u.2:ℂ)*Y i)
    convert H using 1
    · funext t;ring_nf
    · simp only [ofReal_zero,mul_zero,Complex.exp_zero,one_mul];ring

theorem actual_radial_jet {L ρ:ℝ}(lp:0<L)(sp:0<Real.sin ρ)(cp:0<Real.cos ρ)(neg:Bool)(l n:ℕ)
    (Y:TwoVector)(i:AdS5CFT4.SUSY.SchurKK.Spin):
    HasDerivAt (fun x=>physicalPsi L neg l n Y 0 x i)
      (fieldJet L ρ (frequency neg l n)
        (originalMode neg l n ρ).1 (originalMode neg l n ρ).2
        (deriv (originalMode neg l n) ρ).1 (deriv (originalMode neg l n) ρ).2 Y
        (fun _=>0) 0 i) ρ:=by
  have M:HasDerivAt (originalMode neg l n) (deriv (originalMode neg l n) ρ) ρ:=
      (actual_original_jet neg l n sp cp).differentiableAt.hasDerivAt
  have U:HasDerivAt (fun r=>(originalMode neg l n r).1) (deriv (originalMode neg l n) ρ).1 ρ:=by
    simpa using M.hasFDerivAt.fst.hasDerivAt
  have V:HasDerivAt (fun r=>(originalMode neg l n r).2) (deriv (originalMode neg l n) ρ).2 ρ:=by
    simpa using M.hasFDerivAt.snd.hasDerivAt
  have Wt:=actual_warp_weight lp sp cp
  rcases i with i|i
  · have H:=((Wt.ofReal_comp.fun_mul U.ofReal_comp).mul_const (Y i))
    convert H using 1
    · funext x;simp [physicalPsi,spinPair,smul_eq_mul]
    · simp [fieldJet,spinPair,smul_eq_mul];push_cast;ring <;>simp
  · have H:=((Wt.ofReal_comp.fun_mul V.ofReal_comp).mul_const (Y i))
    convert H using 1
    · funext x;simp [physicalPsi,spinPair,smul_eq_mul]
    · simp [fieldJet,spinPair,smul_eq_mul];push_cast;ring <;>simp

theorem actual_IIB_selected_Dirac {L ρ:ℝ}(lp:0<L)(sp:0<Real.sin ρ)(cp:0<Real.cos ρ)
    (neg:Bool)(l n:ℕ)(Y:TwoVector)(DY:Fin 3→TwoVector)
    (eig:sphereDirac Y DY=(-I*(kappa neg l:ℂ))•Y):
    actualDirac (A L ρ) (B L ρ) (AD L ρ) (BD L ρ) (massDimensionless/L)
      (physicalPsi L neg l n Y 0 ρ)
      (fieldJet L ρ (frequency neg l n)
        (originalMode neg l n ρ).1 (originalMode neg l n ρ).2
        (deriv (originalMode neg l n) ρ).1 (deriv (originalMode neg l n) ρ).2 Y DY)=0:=by
  let u:=originalMode neg l n ρ
  let d:=deriv (originalMode neg l n) ρ
  let ω:=frequency neg l n
  have E:=actual_original_mode neg l n sp cp
  have F:=congrArg Prod.fst E
  have G:=congrArg Prod.snd E
  simp [pot,J,X,Z] at F G
  have H:(massDimensionless/L)*L/Real.cos ρ=massDimensionless/Real.cos ρ:=by field_simp [lp.ne']
  simp only [physicalPsi,ofReal_zero,mul_zero,Complex.exp_zero,one_smul]
  rw [actual_original_separation lp sp cp _ _ _ _ _ _ _ Y DY eig,H]
  have B1:ω*u.1-(massDimensionless/Real.cos ρ*u.1+d.2+kappa neg l/Real.sin ρ*u.2)=0:=by
    unfold ω u d;linear_combination -F
  have B2:-ω*u.2-d.1+kappa neg l/Real.sin ρ*u.1-massDimensionless/Real.cos ρ*u.2=0:=by
    unfold ω u d;linear_combination G
  change spinPair (((weight L ρ/A L ρ)*(ω*u.1-(massDimensionless/Real.cos ρ*u.1+d.2+kappa neg l/Real.sin ρ*u.2)):ℝ):ℂ)
      (((weight L ρ/A L ρ)*(-ω*u.2-d.1+kappa neg l/Real.sin ρ*u.1-massDimensionless/Real.cos ρ*u.2):ℝ):ℂ) Y=0
  rw [B1,B2,mul_zero,ofReal_zero]
  ext i;rcases i with i|i <;>simp [spinPair]
#print axioms actual_time_jet
#print axioms actual_radial_jet
#print axioms actual_IIB_selected_Dirac
end AdS5CFT4.Gauge.GlobalDirac.Regular
