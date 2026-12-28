import AdS5CFT4.SUSY.RChannelLowWeights
import AdS5CFT4.SUSY.RChannelExchangeParity
import AdS5CFT4.SUSY.PhysicalWardSources

/-! Actual six-channel decomposition of the finite-color
stress-tensor-multiplet scalar Wick correlator and its exact
Ward-dressed long-sector addition, in the physically realized
source chart. No OPE coefficient of an interacting theory is
guessed from the free result. -/
noncomputable section
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected
open AdS5CFT4.Protected.StressWick
open AdS5CFT4.Protected.Witten.Contact.Four
open AdS5CFT4.SUSY.PhysicalWard

def stressLabels:Finset Label:={(0,0),(1,0),(1,1),(2,0),(2,1),(2,2)}
lemma stress_labels_valid(i:Label)(hi:i∈stressLabels):i.2 ≤ i.1:=by
 simp [stressLabels] at hi
 rcases hi with h|h|h|h|h|h <;>subst i <;>decide

def freeCoeff(ξ X Y:ℝ):Label→ℝ
 | (0,0)=> -(3*X^2+X*Y*ξ+10*X*ξ+3*Y^2+10*Y*ξ+60)/120
 | (1,0)=> (X-Y)*(X+Y+2*ξ)/24
 | (1,1)=> -(6*X^2+X*Y*ξ+10*X*ξ+6*Y^2+10*Y*ξ)/120
 | (2,0)=> (-2*X^2+X*Y*ξ-2*Y^2)/120
 | (2,1)=> (X-Y)*(X+Y)/40
 | (2,2)=> -(X^2+X*Y*ξ+Y^2)/120
 | _=>0

def freeBody(ξ X Y:ℝ):ℝ→ℝ→ℝ:=fun a b=>StressWick.free ξ (X*rs a b) (Y*rt a b)

theorem free_expansion(ξ X Y:ℝ):
 freeBody ξ X Y=finiteExpansion stressLabels (freeCoeff ξ X Y):=by
 funext a b
 norm_num [freeBody,StressWick.free,finiteExpansion,stressLabels,freeCoeff,
  realHarm00,realHarm10,realHarm11,realHarm20,realHarm21,realHarm22]
 ring
theorem free_projected(ξ X Y:ℝ)(n m:ℕ)(hm:m≤n):
 projection n m (freeBody ξ X Y)=
 if (n,m)∈stressLabels then freeCoeff ξ X Y (n,m) else 0:=by
 rw [free_expansion,actual_projection _ _ hm _ _ stress_labels_valid]

/-- The actual Wick numerator/denominator, not a prescribed
free polarization polynomial: choose the real roots' true
null complex six-component sources. -/
def measuredBody(d:ℕ)(x y w v:E4):ℝ→ℝ→ℝ:=fun a b=>
 let Y:=sources (a:ℂ) (b:ℂ)
 let g:=position x y w v (Y 0) (Y 1) (Y 2) (Y 3)
 (rawFour d g/(rawTwo d (g 1)*rawTwo d (g 11))).re
theorem measured_read {d:ℕ}(hd:0<d){x y w v:E4}(h:separated x y w v):
 measuredBody d x y w v=freeBody (4/(d:ℝ)) (U x y w v) (U x y w v/V x y w v):=by
 funext a b
 unfold measuredBody
 dsimp only
 obtain ⟨N,S,T⟩:=measured_sources (a:ℂ) (b:ℂ)
 have H:pol (sources a b 0) (sources a b 1)*pol (sources a b 2) (sources a b 3)≠0:=
  N.trans_ne (by norm_num)
 rw [physical_free hd h _ _ _ _ H,S,T]
 have E:StressWick.free ((4:ℂ)/d) ((↑(U x y w v):ℂ)*((a:ℂ)*b))
   ((↑(U x y w v):ℂ)/↑(V x y w v)*((1-(a:ℂ))*(1-(b:ℂ))))=
    (freeBody (4/(d:ℝ)) (U x y w v) (U x y w v/V x y w v) a b:ℂ):=by
  unfold freeBody StressWick.free rs rt
  push_cast
  rfl
 rw [E,Complex.ofReal_re]

theorem measured_stress_projection {d:ℕ}(hd:0<d){x y w v:E4}(h:separated x y w v)
 (n m:ℕ)(hm:m≤n):
 projection n m (measuredBody d x y w v)=
 if (n,m)∈stressLabels then freeCoeff (4/(d:ℝ)) (U x y w v) (U x y w v/V x y w v) (n,m)
 else 0:=by
 rw [measured_read hd h,free_projected _ _ _ _ _ hm]

/-- The exact dynamical Ward prefactor in the same six
normalizations, not a fitted all-coupling function. -/
def wardCoeff(z w:ℝ):Label→ℝ
 | (0,0)=> -(3*w^2*z^2-12*w^2*z+10*w^2-12*w*z^2+64*w*z-60*w+10*z^2-60*z+60)/120
 | (1,0)=> (w-2)*(z-2)*(w*z-w-z)/24
 | (1,1)=> -(6*w^2*z^2-15*w^2*z+10*w^2-15*w*z^2+10*w*z+10*z^2)/120
 | (2,0)=> -w*z*(2*w*z-3*w-3*z+6)/120
 | (2,1)=> w*z*(w*z-w-z)/40
 | (2,2)=> -w^2*z^2/120
 | _=>0

def fullBody(ξ z w h:ℝ):ℝ→ℝ→ℝ:=fun a b=>
 freeBody ξ (z*w) (z*w/((1-z)*(1-w))) a b+Ward2222.pref z w a b*h
theorem full_expansion(ξ z w h:ℝ):
 fullBody ξ z w h=finiteExpansion stressLabels
   (fun i=>freeCoeff ξ (z*w) (z*w/((1-z)*(1-w))) i+h*wardCoeff z w i):=by
 funext a b
 norm_num [fullBody,freeBody,StressWick.free,Ward2222.pref,finiteExpansion,stressLabels,freeCoeff,wardCoeff,
  realHarm00,realHarm10,realHarm11,realHarm20,realHarm21,realHarm22,rs,rt]
 ring
theorem full_projected(ξ z w h:ℝ)(n m:ℕ)(hm:m≤n):
 projection n m (fullBody ξ z w h)=
 if (n,m)∈stressLabels then
   freeCoeff ξ (z*w) (z*w/((1-z)*(1-w))) (n,m)+h*wardCoeff z w (n,m) else 0:=by
 rw [full_expansion,actual_projection _ _ hm _ _ stress_labels_valid]

lemma stress_bose_parity(ell:ℕ)(i:Label)(hi:i∈stressLabels):
 Even (ell+i.1+i.2)↔
 if i=(1,0)∨i=(2,1) then Odd ell else Even ell:=by
 simp [stressLabels] at hi
 rcases hi with H|H|H|H|H|H <;>subst i <;>simp [Nat.even_add,Nat.not_even_iff_odd]

#print axioms measured_stress_projection
#print axioms full_projected
#print axioms stress_bose_parity
end AdS5CFT4.SUSY.RChannel
