import AdS5CFT4.Moduli.GlobalKGPolynomial
/-! Kodama–Ishibashi reduced gravitational master inputs in global
AdS5: Ishibashi–Wald hep-th/0402184v4 eqs. (78),(89),(124), or
(126)–(128), with S³ dimension n=3. Their angle runs from boundary
to center; here ρ runs oppositely, x=sin²ρ. Thus the master
Schrödinger operator has (σ²−1/4)/sin²ρ+(ν²−1/4)/cos²ρ,
σ=ℓ+1 and ν=0,1,2 for scalar, vector, tensor respectively.
The scalar ν=0 case requires a boundary choice; this module takes
the log-free regular branch only, not every positive self-adjoint
extension. Scalar/vector metric reconstruction is external KI
input, independent of the actual tensor calculation. -/
noncomputable section
namespace AdS5CFT4.Gauge.GlobalGraviton
open Real Filter Set Polynomial
open scoped Topology Polynomial
open AdS5CFT4.Moduli.GlobalKG (poly eigen omega jacobi_actual_eval polynomial_quantization)
open AdS4CFT3.GlobalSpectrum (hyperOp)

inductive Kind | scalar | vector | tensor deriving DecidableEq
def nu : Kind→ℕ | .scalar=>0 | .vector=>1 | .tensor=>2
def Delta (s:Kind):ℝ:=(nu s:ℝ)+2
def alpha(l:ℕ):ℝ:=(l:ℝ)/2+3/4
def beta(s:Kind):ℝ:=(nu s:ℝ)/2+1/4
def P (s:Kind)(l n:ℕ):ℝ[X]:=poly (Delta s) l n
def frequency (s:Kind)(l n:ℕ):ℝ:=omega (Delta s) l n
def shape(a b x:ℝ):ℝ:=x^a*(1-x)^b
def slope(a b x:ℝ):ℝ:=a/x-b/(1-x)
def slopeD(a b x:ℝ):ℝ:= -a/x^2-b/(1-x)^2

theorem shape_first (a b:ℝ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (shape a b) (slope a b x*shape a b x) x:=by
  have h₁:=Real.hasDerivAt_rpow_const (p:=a) (Or.inl xp.ne')
  have inn:HasDerivAt (fun y:ℝ=>1-y) (-1) x:=by
    convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;>first | rfl | norm_num [id]
  have h₂:=(Real.hasDerivAt_rpow_const (p:=b) (Or.inl (sub_pos.mpr xh).ne')).comp x inn
  have E:=h₁.fun_mul h₂
  convert E using 1
  · rfl
  · unfold shape slope
    simp only [Function.comp_apply]
    rw [Real.rpow_sub xp,Real.rpow_sub (sub_pos.mpr xh)]
    simp only [Real.rpow_one]
    field_simp [xp.ne',(sub_pos.mpr xh).ne'];ring

theorem slope_first (a b:ℝ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (slope a b) (slopeD a b x) x:=by
  have inn:HasDerivAt (fun y:ℝ=>1-y) (-1) x:=by
    convert (hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id x) using 1 <;>first | rfl | norm_num [id]
  have E:=((hasDerivAt_const x a).div (hasDerivAt_id x) xp.ne').sub
    ((hasDerivAt_const x b).div inn (sub_pos.mpr xh).ne')
  convert E using 1
  · rfl
  · unfold slopeD
    simp only [id_eq]
    field_simp [xp.ne',(sub_pos.mpr xh).ne'];ring

def masterJet(s:Kind)(w:ℝ)(l:ℕ)(x u d dd:ℝ):ℝ:=
    4*x*(1-x)*dd+2*(1-2*x)*d+
      (w^2-(((l:ℝ)+1)^2-1/4)/x-((nu s:ℝ)^2-1/4)/(1-x))*u

theorem actual_conjugacy(s:Kind)(w:ℝ)(l:ℕ)(x u d dd:ℝ)(hx:x≠0)(hy:1-x≠0):
    masterJet s w l x u (d+slope (alpha l) (beta s) x*u)
      (dd+2*slope (alpha l) (beta s) x*d+
        ((slope (alpha l) (beta s) x)^2+slopeD (alpha l) (beta s) x)*u)=
    4*(x*(1-x)*dd+((l:ℝ)+2-((l:ℝ)+Delta s+1)*x)*d+
      (w^2-(Delta s+l)^2)/4*u):=by
  unfold masterJet slope slopeD alpha beta Delta
  field_simp [hx,hy] <;>ring

def mode(s:Kind)(l n:ℕ)(x:ℝ):ℝ:=shape (alpha l) (beta s) x*(P s l n).eval x
def modeD(s:Kind)(l n:ℕ)(x:ℝ):ℝ:=shape (alpha l) (beta s) x*
    ((P s l n).derivative.eval x+slope (alpha l) (beta s) x*(P s l n).eval x)
def modeDD(s:Kind)(l n:ℕ)(x:ℝ):ℝ:=shape (alpha l) (beta s) x*
    ((P s l n).derivative.derivative.eval x+
      2*slope (alpha l) (beta s) x*(P s l n).derivative.eval x+
      ((slope (alpha l) (beta s) x)^2+slopeD (alpha l) (beta s) x)*(P s l n).eval x)

theorem mode_first(s:Kind)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (mode s l n) (modeD s l n x) x:=by
  have H:=(shape_first (alpha l) (beta s) xp xh).fun_mul ((P s l n).hasDerivAt x)
  convert H using 1
  · rfl
  · unfold modeD;ring
theorem mode_second(s:Kind)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    HasDerivAt (deriv (mode s l n)) (modeDD s l n x) x:=by
  have H:=(shape_first (alpha l) (beta s) xp xh).fun_mul
    (((P s l n).derivative.hasDerivAt x).add ((slope_first (alpha l) (beta s) xp xh).fun_mul ((P s l n).hasDerivAt x)))
  have D:HasDerivAt (modeD s l n) (modeDD s l n x) x:=by
    convert H using 1
    · rfl
    · unfold modeDD; simp only [Pi.add_apply,Pi.mul_apply];ring
  apply D.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds (show x∈Ioo (0:ℝ) 1 from ⟨xp,xh⟩)] with y hy
  exact (mode_first s l n hy.1 hy.2).deriv

theorem actual_master_mode(s:Kind)(l n:ℕ){x:ℝ}(xp:0<x)(xh:x<1):
    masterJet s (frequency s l n) l x (mode s l n x) (modeD s l n x) (modeDD s l n x)=0:=by
  let p:=P s l n
  let a:=shape (alpha l) (beta s) x
  let w:=frequency s l n
  have H:=actual_conjugacy s w l x (p.eval x) (p.derivative.eval x) (p.derivative.derivative.eval x)
    xp.ne' (sub_pos.mpr xh).ne'
  have e:(w^2-(Delta s+l)^2)/4=eigen (Delta s) l n:=by unfold w frequency omega eigen;ring
  calc
    _=a*masterJet s w l x (p.eval x)
       (p.derivative.eval x+slope (alpha l) (beta s) x*p.eval x)
       (p.derivative.derivative.eval x+2*slope (alpha l) (beta s) x*p.derivative.eval x+
          ((slope (alpha l) (beta s) x)^2+slopeD (alpha l) (beta s) x)*p.eval x):=by
      unfold a p w masterJet mode modeD modeDD;ring
    _=_:=by
      rw [H,e]
      change a*(4*(x*(1-x)*_+_+_))=0
      unfold p P
      rw [jacobi_actual_eval];ring

theorem actual_frequency (s:Kind)(l n:ℕ):
    frequency s l n=(l:ℝ)+(nu s:ℝ)+2+2*n:=by unfold frequency omega Delta;ring
theorem quantization(s:Kind)(l n:ℕ){w:ℝ}(wp:0<w)(p:ℝ[X])
    (hp:p.coeff n≠0)(ht:p.coeff (n+1)=0)
    (H:hyperOp ((Delta s+l-w)/2) ((Delta s+l+w)/2) ((l:ℝ)+2) p=0):
    w=frequency s l n:=by
  exact polynomial_quantization l n p hp ht (by unfold Delta;positivity) H

#print axioms actual_conjugacy
#print axioms mode_first
#print axioms mode_second
#print axioms actual_master_mode
#print axioms quantization
end AdS5CFT4.Gauge.GlobalGraviton
