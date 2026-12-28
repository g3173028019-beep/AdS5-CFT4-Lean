import AdS5CFT4.Gauge.GlobalMaxwellMetric
import AdS5CFT4.Moduli.GlobalKGPolynomial
/-! Both Maxwell radial indicial factors differ from the scalar KG
prefactor. Transverse: ψ=x^((ℓ+1)/2)(1−x)P(x), ℓ≥1.
Longitudinal charge: Q=x^((ℓ+2)/2)P(x), ℓ≥1.
The two polynomial operators have Δ=3 and Δ=2 respectively in
the reused generic Jacobi notation, NOT scalar mass identifications.
The true frequency follows from the independently measured Maxwell
weights and the exact polynomial equation. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalMaxwell
open Real Polynomial Set Filter
open scoped Topology Polynomial
open AdS5CFT4.Moduli.GlobalKG (poly omega eigen jacobi_actual_eval normalized_mode polynomial_quantization)
open AdS4CFT3.GlobalSpectrum (prefactor logPrefactor logPrefactorDeriv
  prefactor_hasDerivAt logPrefactor_hasDerivAt hyperOp)

def effectiveD (scalar:Bool):ℝ:=if scalar then 2 else 3
def indicialD (scalar:Bool):ℝ:=if scalar then 0 else 2
def indicialL (scalar:Bool)(l:ℕ):ℕ:=l+(if scalar then 2 else 1)
def angularEigen (scalar:Bool)(l:ℕ):ℝ:=if scalar then (l:ℝ)*(l+2) else ((l:ℝ)+1)^2
def frequency (scalar:Bool)(l n:ℕ):ℝ:=omega (effectiveD scalar) l n
def jet (scalar:Bool):ℝ→ℝ→ℝ→ℝ→ℝ→ℝ→ℝ:=if scalar then scalarJet else vectorJet
def P (scalar:Bool)(l n:ℕ):ℝ[X]:=poly (effectiveD scalar) l n
def I (scalar:Bool)(l:ℕ)(x:ℝ):ℝ:=prefactor (indicialD scalar) (indicialL scalar l) x
def A (scalar:Bool)(l:ℕ)(x:ℝ):ℝ:=logPrefactor (indicialD scalar) (indicialL scalar l) x
def AD (scalar:Bool)(l:ℕ)(x:ℝ):ℝ:=logPrefactorDeriv (indicialD scalar) (indicialL scalar l) x
def mode (scalar:Bool)(l n:ℕ)(x:ℝ):ℝ:=I scalar l x*(P scalar l n).eval x
def modeD (scalar:Bool)(l n:ℕ)(x:ℝ):ℝ:=
    I scalar l x*((P scalar l n).derivative.eval x+A scalar l x*(P scalar l n).eval x)
def modeDD (scalar:Bool)(l n:ℕ)(x:ℝ):ℝ:=
    I scalar l x*((P scalar l n).derivative.derivative.eval x+
      2*A scalar l x*(P scalar l n).derivative.eval x+
      ((A scalar l x)^2+AD scalar l x)*(P scalar l n).eval x)

theorem actual_conjugacy (scalar:Bool)(l:ℕ)(w x u du ddu:ℝ)(hx:x≠0)(hy:1-x≠0):
    jet scalar w (angularEigen scalar l) x u (du+A scalar l x*u)
      (ddu+2*A scalar l x*du+((A scalar l x)^2+AD scalar l x)*u)=
      4*(x*(1-x)*ddu+((l:ℝ)+2-((l:ℝ)+effectiveD scalar+1)*x)*du+
        (w^2-(effectiveD scalar+l)^2)/4*u):=by
  cases scalar <;>
    simp only [jet,angularEigen,effectiveD,indicialD,indicialL,A,AD,
      Bool.false_eq_true,ite_false,ite_true,scalarJet,vectorJet,logPrefactor,logPrefactorDeriv,
      Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] <;>
    field_simp [hx,hy] <;>ring

theorem actual_mode_first (scalar:Bool)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (mode scalar l n) (modeD scalar l n x) x:=by
  have h:=(prefactor_hasDerivAt (indicialD scalar) (indicialL scalar l) xp xh).mul
      ((P scalar l n).hasDerivAt x)
  convert h using 1
  · rfl
  · unfold modeD I A;ring

theorem actual_mode_second (scalar:Bool)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (deriv (mode scalar l n)) (modeDD scalar l n x) x:=by
  have hp:=prefactor_hasDerivAt (indicialD scalar) (indicialL scalar l) xp xh
  have hl:=logPrefactor_hasDerivAt (indicialD scalar) (indicialL scalar l) xp.ne' (sub_pos.mpr xh).ne'
  have a:=(P scalar l n).hasDerivAt x
  have b:=(P scalar l n).derivative.hasDerivAt x
  have d:=hp.mul (b.add (hl.mul a))
  have e:HasDerivAt (modeD scalar l n) (modeDD scalar l n x) x:=by
    convert d using 1
    · rfl
    · unfold modeDD I A AD; simp only [Pi.add_apply,Pi.mul_apply];ring
  apply e.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨xp,xh⟩)] with y hy
  exact (actual_mode_first scalar l n hy.1 hy.2).deriv

theorem actual_mode_jet (scalar:Bool)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    jet scalar (frequency scalar l n) (angularEigen scalar l) x
      (mode scalar l n x) (modeD scalar l n x) (modeDD scalar l n x)=0:=by
  let p:=P scalar l n
  let i:=I scalar l x
  let w:=frequency scalar l n
  have h:=actual_conjugacy scalar l w x (p.eval x) (p.derivative.eval x)
      (p.derivative.derivative.eval x) xp.ne' (sub_pos.mpr xh).ne'
  have a:(w^2-(effectiveD scalar+l)^2)/4=eigen (effectiveD scalar) l n:=by unfold w frequency omega eigen;ring
  calc
    _=i*jet scalar w (angularEigen scalar l) x (p.eval x)
      (p.derivative.eval x+A scalar l x*p.eval x)
      (p.derivative.derivative.eval x+2*A scalar l x*p.derivative.eval x+
        ((A scalar l x)^2+AD scalar l x)*p.eval x):=by
      cases scalar <;>simp [mode,modeD,modeDD,jet,vectorJet,scalarJet,i,p,w] <;>ring
    _=_:=by
      rw [h,a]
      change i*(4*(x*(1-x)*_+_+_))=0
      unfold p P
      rw [jacobi_actual_eval];ring

theorem actual_vector_tower {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(l n:ℕ):
    vectorResidual L (frequency false l n) (angularEigen false l) (mode false l n) x=0:=by
  rw [actual_vector_radial lp xp xh _ _ (actual_mode_first false l n xp xh)
      (actual_mode_second false l n xp xh)]
  have E:=actual_mode_jet false l n xp xh
  change vectorJet _ _ _ _ _ _=0 at E
  rw [E,mul_zero]

theorem actual_scalar_tower {L x:ℝ}(lp:0<L)(xp:0<x)(xh:x<1)(l n:ℕ):
    scalarResidual L (frequency true l n) (angularEigen true l) (mode true l n) x=0:=by
  rw [actual_scalar_radial lp xp xh _ _ (actual_mode_first true l n xp xh)
      (actual_mode_second true l n xp xh)]
  have E:=actual_mode_jet true l n xp xh
  change scalarJet _ _ _ _ _ _=0 at E
  rw [E,mul_zero]

theorem positive_polynomial_frequency (scalar:Bool)(l n:ℕ){w:ℝ}(hω:0<w)(p:ℝ[X])
    (hp:p.coeff n≠0)(ht:p.coeff (n+1)=0)
    (h:hyperOp ((effectiveD scalar+l-w)/2) ((effectiveD scalar+l+w)/2) ((l:ℝ)+2) p=0):
    w=frequency scalar l n:=by
  apply polynomial_quantization l n p hp ht _ h
  have hd:0<effectiveD scalar:=by cases scalar <;>norm_num [effectiveD]
  positivity
#print axioms actual_conjugacy
#print axioms actual_vector_tower
#print axioms actual_scalar_tower
#print axioms positive_polynomial_frequency
end AdS5CFT4.Gauge.GlobalMaxwell
