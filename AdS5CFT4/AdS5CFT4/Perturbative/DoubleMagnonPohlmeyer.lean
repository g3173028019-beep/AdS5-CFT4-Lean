import AdS5CFT4.Perturbative.DoubleMagnonDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-! # The Pohlmeyer field is a genuine colliding sine–Gordon pair

Independently differentiate the reduced angle, not just its asymptotic
centres. Its cosine is the light-cone tangent overlap of the target
string, and it satisfies the sine–Gordon PDE including the time of
collision where the embedding temporarily collapses. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real
set_option linter.unusedSimpArgs false

def tanq (v T U : ℝ) :=sinh (v*T)/(v*cosh U)
def reduced (v T U : ℝ) :=4*arctan (tanq v T U)
theorem trig4 (r : ℝ) :
    cos (4*arctan r)=1-8*r^2/(1+r^2)^2 ∧
    sin (4*arctan r)=4*r*(1-r^2)/(1+r^2)^2:=by
  have P : 0<1+r^2:=by positivity
  have K : sqrt (1+r^2)≠0:=(sqrt_pos.2 P).ne'
  have G : sqrt (1+r^2)^2=1+r^2:=sq_sqrt P.le
  have A : cos (2*arctan r)=(1-r^2)/(1+r^2):=by
    rw [cos_two_mul,cos_arctan];field_simp [K,P.ne'];linear_combination -(1-r^2+ (1+r^2))*G
  have B : sin (2*arctan r)=2*r/(1+r^2):=by
    rw [sin_two_mul,sin_arctan,cos_arctan];field_simp [K,P.ne'];grobner
  rw [show 4*arctan r=2*(2*arctan r) by ring,cos_two_mul,sin_two_mul,A,B]
  constructor <;>field_simp [P.ne'] <;>ring

theorem physical_overlap {v : ℝ} (V : 0<v) (T U : ℝ) :
    cos (reduced v T U)=1-2*scaledDensity v T U:=by
  rw [reduced,(trig4 _).1]
  let y:=cosh U;let m:=sinh (v*T)
  have Y : 0<y:=cosh_pos _
  have Z : 0<v^2*y^2+m^2:=by positivity
  have L : 1+(m/(v*y))^2=(v^2*y^2+m^2)/(v*y)^2:=by field_simp [V.ne',Y.ne'] <;>ring
  change 1-8*(m/(v*y))^2/(1+(m/(v*y))^2)^2=1-2*(2*v*m*y/(v^2*y^2+m^2))^2
  rw [L];field_simp [V.ne',Y.ne',Z.ne'];ring

def jarct (f : J) : J:=⟨4*arctan f.val,4*f.d/(1+f.val^2),
  4*(f.dd*(1+f.val^2)-2*f.val*f.d^2)/(1+f.val^2)^2⟩
theorem arct_good {f : ℝ→J} (F : Good f) : Good (fun t=>jarct (f t)):=by
  intro t;have N : 0<1+(f t).val^2:=by positivity
  constructor
  · apply (((hasDerivAt_arctan _).comp t (F t).1).const_mul 4).congr_deriv;dsimp [jarct];ring
  · apply (((F t).2.const_mul 4).div (((F t).1.pow 2).const_add 1) N.ne').congr_deriv
    dsimp [jarct];ring

def rtan (v T U : ℝ) : J:=jquot (js v T) (konst (v*cosh U))
def rspace (v T U : ℝ) : J:=jquot (konst (sinh (v*T))) (times (konst v) (jc 1 U))

theorem reduced_jets {v : ℝ} (V : 0<v) (T U : ℝ) :
    deriv (deriv (fun t=>reduced v t U)) T=(jarct (rtan v T U)).dd ∧
    deriv (deriv (reduced v T)) U=(jarct (rspace v T U)).dd:=by
  have F : Good (fun t=>jarct (rtan v t U)):=arct_good (good_div (good_s _) (good_const _) (fun _=>(mul_pos V (cosh_pos _)).ne'))
  have G : Good (fun u=>jarct (rspace v T u)):=arct_good (good_div (good_const _) (good_mul (good_const _) (good_c _))
    (fun _=>(mul_pos V (cosh_pos _)).ne'))
  have A : deriv (fun t=>reduced v t U)=fun t=>(jarct (rtan v t U)).d:=funext fun t=>(F t).1.deriv
  have X : (fun u=>(jarct (rspace v T u)).val)=reduced v T:=by funext u;simp [jarct,rspace,jquot,konst,times,jc,reduced,tanq]
  have B : deriv (reduced v T)=fun u=>(jarct (rspace v T u)).d:=by rw [←X];exact funext fun u=>(G u).1.deriv
  rw [A,B];exact ⟨(F T).2.deriv,(G U).2.deriv⟩

theorem nonlinear_SG {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (T U : ℝ) :
    deriv (deriv (fun t=>reduced v t U)) T-deriv (deriv (reduced v T)) U= -s^2*sin (reduced v T U):=by
  obtain ⟨A,B⟩:=reduced_jets V T U
  rw [A,B,reduced,(trig4 _).2]
  let x:=sinh U;let y:=cosh U;let m:=sinh (v*T);let h:=cosh (v*T)
  have Y : 0<y:=cosh_pos _
  have X : y^2-x^2=1:=cosh_sq_sub_sinh_sq U
  have M : h^2-m^2=1:=cosh_sq_sub_sinh_sq (v*T)
  have Z : 0<1+(m/(v*y))^2:=by positivity
  simp only [jarct,rtan,rspace,jquot,js,jc,konst,times,one_mul,mul_one,mul_zero,zero_mul,
    add_zero,zero_add,sub_zero,zero_sub,tanq,one_pow]
  rw [←show x=sinh U from rfl,←show y=cosh U from rfl,←show m=sinh (v*T) from rfl,←show h=cosh (v*T) from rfl]
  field_simp [V.ne',Y.ne',Z.ne'];grobner

end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.nonlinear_SG
