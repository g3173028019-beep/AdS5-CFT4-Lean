import AdS5CFT4.Protected.Mixed22ppSourceBridge
import AdS5CFT4.SUSY.RChannelStressCrossCoefficients

/-! p=2 actual tree-level Witten Mellin amplitude, including
all original exchanges and the actual quartic action measured
by Protected.MixedQuartic.SourceBridge. Its homogeneous
polarization numerator is put in a manifestly permutation
covariant form, rather than assuming a crossing equation.
The physical channel naming is SourceBridge T=(13)(24), i.e.
its c multiplies the q channel and d the r channel. The
statement is rational Mellin exchange, not a common-strip
real inverse transform or a complex contour exchange. -/
noncomputable section
namespace AdS5CFT4.SUSY.RChannel
open AdS5CFT4.Protected.MixedQuartic
open AdS5CFT4.Protected.Witten.MixedExchange
open Real

def den(a c d:ℝ):ℝ:=(1-a)*(1-c)*(1-d)
def diagCoeff(x y:ℝ):ℝ:=x*(x-1)*y*(y-1)/2
def mixCoeff(x y z:ℝ):ℝ:=
 -z*(z-1)*(x*(x-1)+y*(y-1)-z*(z+1))/2
def treeNum(a c d P Q R:ℝ):ℝ:=
 diagCoeff c d*P^2+mixCoeff a c d*P*Q+mixCoeff a d c*P*R+
 diagCoeff a d*Q^2+mixCoeff c d a*Q*R+diagCoeff a c*R^2

theorem measured_ward_num(a c d s t:ℝ)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 FullRational.ward 2 a a c d s t=treeNum a c d 1 s t/den a c d:=by
 unfold FullRational.ward treeNum den diagCoeff mixCoeff
 field_simp [sub_ne_zero.mpr ha.symm,sub_ne_zero.mpr hc.symm,sub_ne_zero.mpr hd.symm]
 ring

theorem physical_tree_num {A:ℝ}(hA:0<A)(a c d s t:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 SourceBridge.fullSource A 0 a a c d s t=
 SourceBridge.scale A 2*(treeNum a c d 1 s t/den a c d):=by
 rw [SourceBridge.actual_full_source hA 0 _ _ _ _ _ _ ha hc hd]
 change SourceBridge.scale A 2*FullRational.bulk 2 a a c d s t=_
 rw [FullRational.full_tree_identity 2 a a c d s t (by ring) hD
  (by norm_num) (by norm_num) (by norm_num) ha hc hd,measured_ward_num a c d s t ha hc hd]

/-- Simultaneous permutation of actual Mellin pair arguments
and the original homogeneous R-pairing coordinates. -/
theorem num_swap12(a c d P Q R:ℝ):
 treeNum a c d P Q R=treeNum a d c P R Q:=by
 unfold treeNum diagCoeff mixCoeff;ring
theorem num_swap13(a c d P Q R:ℝ):
 treeNum a c d P Q R=treeNum d c a R Q P:=by
 unfold treeNum diagCoeff mixCoeff;ring
theorem num_swap14(a c d P Q R:ℝ):
 treeNum a c d P Q R=treeNum c a d Q P R:=by
 unfold treeNum diagCoeff mixCoeff;ring
lemma den_swap12(a c d:ℝ):den a c d=den a d c:=by unfold den;ring
lemma den_swap13(a c d:ℝ):den a c d=den d c a:=by unfold den;ring
lemma hom_num(a c d t s:ℝ)(ht:t≠0):
 treeNum a c d t s 1=t^2*treeNum a c d 1 (s/t) (1/t):=by
 unfold treeNum
 field_simp [ht] <;>ring

theorem physical_swap13 {A:ℝ}(hA:0<A)(a c d s t:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1)(ht:t≠0):
 SourceBridge.fullSource A 0 a a c d s t=
 t^2*SourceBridge.fullSource A 0 d d c a (s/t) (1/t):=by
 rw [physical_tree_num hA a c d s t hD ha hc hd,
     physical_tree_num hA d c a (s/t) (1/t) (by linarith) hd hc ha,
     num_swap13 a c d 1 s t,den_swap13 a c d,hom_num d c a t s ht]
 ring

theorem physical_swap12 {A:ℝ}(hA:0<A)(a c d s t:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1):
 SourceBridge.fullSource A 0 a a c d s t=
 SourceBridge.fullSource A 0 a a d c t s:=by
 rw [physical_tree_num hA a c d s t hD ha hc hd,
     physical_tree_num hA a d c t s (by linarith) ha hd hc,
     num_swap12 a c d 1 s t,den_swap12 a c d]

def mellinMeasure(a c d:ℝ):ℝ:=Gamma a^2*Gamma c^2*Gamma d^2
lemma measure_swap13(a c d:ℝ):mellinMeasure a c d=mellinMeasure d c a:=by unfold mellinMeasure;ring
lemma measure_swap12(a c d:ℝ):mellinMeasure a c d=mellinMeasure a d c:=by unfold mellinMeasure;ring
theorem actual_weighted_swap13 {A:ℝ}(hA:0<A)(a c d s t:ℝ)
 (hD:d=2-a-c)(ha:a≠1)(hc:c≠1)(hd:d≠1)(ht:t≠0):
 mellinMeasure a c d*SourceBridge.fullSource A 0 a a c d s t=
 t^2*(mellinMeasure d c a*SourceBridge.fullSource A 0 d d c a (s/t) (1/t)):=by
 rw [physical_swap13 hA a c d s t hD ha hc hd ht,measure_swap13 a c d]
 ring

#print axioms physical_tree_num
#print axioms physical_swap13
#print axioms physical_swap12
#print axioms actual_weighted_swap13
end AdS5CFT4.SUSY.RChannel
