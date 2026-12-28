import AdS5CFT4.Gauge.IIBShearVariation
/-! # IIB binormal derivative before imposing the horizon geometry
In the Euclidean normal plane the independent sectional perturbation
has Riemann entries (+1,-1,-1,+1), scalar variation 2. Dividing its
Lagrangian derivative by the Einstein value is the relative Wald
coefficient. Analytic continuation in precisely one normal index pair
has the same sign for the reference and corrected ratio. -/
noncomputable section
namespace AdS5CFT4.Gauge.IIBShear
open Polynomial AdS5CFT4.Localization BlackStringCartan BlackStringWeyl BlackStringProduct BlackR4Contraction
variable {ι:Type*} [Fintype ι] [DecidableEq ι]
theorem quartic_deriv (a b:Weight ι ℝ):HasDerivAt (fun t:ℝ=>diagInvariant (a+t • b)) (L4 a b) 0:=by
  have d:=(response a b 0).hasDerivAt 0
  have e:(fun t:ℝ=>(response a b 0).eval t)=(fun t=>diagInvariant (a+t • b)):=by funext t;simp [original]
  rw [e,←coeff_zero_eq_eval_zero,coeff_derivative] at d
  simpa [(coefficients a b 0).1] using d
def plane (t:ℝ):Weight Ten ℝ:=t • realW (raw code10 .normal)
def Lagr (g:ℝ) (k:Weight Ten ℝ):=Sc k+g*twiceW (diagonal (weyl 10 k))/2
theorem geometric_base {L H r:ℝ} (hL:0<L) (hH:0≤H) (hr:H<r):
    weyl 10 (sectionalR L H r)=(X L H r) • realW extweight:=by
  funext i j
  calc _=schSection L H r i j:=by
         by_cases e:i=j <;> simp [weyl,schSection,sh,Ric,Sc,scalar,ric,e] <;>ring
       _=_:=subtracted hL hH hr i j
theorem normal_scalar (t:ℝ):Sc (plane t)=2*t:=by
  have H:∀i,Ric (realW (raw code10 .normal)) i=(ricC .normal (code10 i):ℝ):=by
    intro i;unfold Ric realW;exact_mod_cast contractions10.1 .normal i
  have S:Sc (realW (raw code10 .normal))=2:=by
    unfold Sc;simp_rw [H];exact_mod_cast contractions10.2 .normal
  simpa [Sc,Ric,plane,←Finset.mul_sum,mul_comm] using congrArg (fun x:ℝ=>x*t) S
theorem true_wald_plane {L H r:ℝ} (hL:0<L) (hH:0≤H) (hr:H<r) (g:ℝ):
    HasDerivAt (fun t:ℝ=>Lagr g (sectionalR L H r+plane t)) (2+g*(120*(X L H r)^3)) 0:=by
  let a:Weight Ten ℝ:=X L H r • realW extweight
  let b:=weyl 10 (realW (raw code10 .normal))
  have d:=quartic_deriv a b
  have l:L4 a b=120*(X L H r)^3:=by
    dsimp [a,b];rw [projected10,L_base,L_scale,castL,show L4 extweight (direction 10 code10 .normal)=8640 from linearOrbit10 .normal];push_cast;ring
  have f (t:ℝ):weyl 10 (sectionalR L H r+plane t)=a+t • b:=by rw [weyl_add,geometric_base hL hH hr];exact congrArg (fun z=>a+z) (weyl_scale 10 t _)
  have sym_a:∀i j,extweight i j=extweight j i:=by decide
  have sym_b:∀i j,direction 10 code10 .normal i j=direction 10 code10 .normal j i:=by decide
  have z_a:∀i,extweight i i=0:=by decide
  have z_b:∀i,direction 10 code10 .normal i i=0:=by decide
  have E (t:ℝ):Lagr g (sectionalR L H r+plane t)=Sc (sectionalR L H r)+2*t+g*diagInvariant (a+t • b):=by
    have s:Sc (sectionalR L H r+plane t)=Sc (sectionalR L H r)+2*t:=by
      rw [←normal_scalar];simp [Sc,Ric,Finset.sum_add_distrib]
    unfold Lagr;rw [s,f,offshell]
    · ring
    · intros i;dsimp [a,b];rw [projected10];simp [realW,z_a,z_b]
    · intro i j;dsimp [a,b];rw [projected10];simp [realW,sym_a i j,sym_b i j]
  rw [l] at d;simp_rw [E]
  simpa using! (((hasDerivAt_const (0:ℝ) (Sc (sectionalR L H r))).add ((hasDerivAt_id (0:ℝ)).const_mul 2)).add (d.const_mul g))
theorem relative_wald_limit {L H:ℝ} (hL:0<L) (hH:0<H) (g:ℝ):
    Filter.Tendsto (fun r:ℝ=>(2+g*(120*(X L H r)^3))/2) (nhdsWithin H (Set.Ioi H)) (nhds (1+60*g/L^6)):=by
  have e:(2+g*(120*(X L H H)^3))/2=1+60*g/L^6:=by unfold BlackStringWeyl.X;field_simp [hH.ne',hL.ne'];ring
  rw [←e];apply ContinuousAt.continuousWithinAt;unfold BlackStringWeyl.X;fun_prop (disch:=positivity)
#print axioms true_wald_plane
#print axioms relative_wald_limit
end AdS5CFT4.Gauge.IIBShear
