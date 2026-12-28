import AdS5CFT4.SUSY.TwistSixStringVertices
import AdS5CFT4.SUSY.TwistSixContactContiguous
import AdS5CFT4.SUSY.TwistSixDiagonalMeasured
import AdS5CFT4.SUSY.OneLoopStringInterference

/-! # Two independently projected R⁴ tree entries in the twist-six space
Subtract the actual descendant of the lower 2222 contact before taking the
quadratic unitarity cut. No assumption about the 3333 R⁴ matrix element,
nor about the rotation of the string-corrected eigenvectors, is needed
for the projected 2222 interference or R⁴ square. -/
open Real Filter
open scoped Topology
noncomputable section
namespace AdS5CFT4.SUSY.MixedString
open MixedTree MixedDesc MixedCross PositiveBlock MixedSix MixedRow OneLoopLC Hahn

def seedCoef:ℝ:= -216/7
def r22:ℝ:= -737280/7
def r23:ℝ:=552960
def scaledWave (a x y:ℝ):=a*detOf seed4 x y

theorem scalar_det {x y:ℝ}(p:0<x)(h:x<1)(q:0<y)(k:y<1):
    detOf seed4 x y=realWave 4 3 x y/(x*y)^4:=by
  unfold detOf realWave;rw [seed_eq p.le h,seed_eq q.le k,f_agree p.le h,f_agree q.le k]
  rw [show (4:ℝ)=((4:ℕ):ℝ) by norm_num,show (3:ℝ)=((3:ℕ):ℝ) by norm_num]
  simp only [Real.rpow_natCast];field_simp [p.ne',q.ne'] <;>ring

theorem leading_contact {V:ℝ}(v:0<V)(h:V≤1):120*coeffLog Hahn.M0 V=(seedCoef*seed4 (1-V):ℝ):=by
  rw [splitR v h,seed_eq (sub_nonneg.mpr h) (by linarith)];unfold block0 seedCoef;push_cast;ring

theorem scaled_ancestor {z:ℝ}(p:0<z)(h:z<1)(a:ℝ):Tendsto
    (fun y↦(scaledWave a (X (1-z) y) y-a*seed4 z)/(y*X (1-z) y))
    (𝓝[>] 0) (𝓝 (a*(32/63)*series 5 z)):=by
  have T:Tendsto seed4 (𝓝[>] 0) (𝓝 1):=by rw [←seed_zero];exact (seed_cont (by norm_num) (by norm_num)).tendsto.mono_left nhdsWithin_le_nhds
  have H:=(actual_jet p h (scalar_jet p.le h).1 T).const_mul a
  rw [contiguous p h,←mul_assoc] at H
  apply H.congr';filter_upwards with y;unfold scaledWave;ring

theorem projections {V:ℝ}(v:0<V)(h:V<1):
    (sing22 V).re-seedCoef*(32/63)*series 5 (1-V)= -(4608/49)*MixedRow.block 0 (1-V) ∧
    (sing23 V).re=(2304/7)*MixedRow.block 0 (1-V):=by
  have R:=original_rows v h.le;rw [R.1,R.2];unfold seedCoef MixedRow.block collinear;norm_num [Complex.mul_re] <;>ring

theorem absolute_inputs:
    16*(-4608/49:ℝ)=common 0*r22 ∧ 24*(2304/7:ℝ)=common 0*r23:=by
  norm_num [common,TwistFour.fac,r22,r23,Nat.factorial]

def momentShift (l:ℕ)(w:ℝ):=
    (m22+(if l=0 then w*r22 else 0))^2/a2 l+(m23+(if l=0 then w*r23 else 0))^2/a3 l
def unitMoment (l:ℕ)(w:ℝ):=common l/128*momentShift l w

theorem projected_square {l:ℕ}(u v p q x y w:ℝ)
    (A:u^2+v^2=a2 l)(B:p^2+q^2=a3 l)(O:u*p+v*q=0)
    (E:u^2*x+v^2*y=m22+(if l=0 then w*r22 else 0))
    (F:u*p*x+v*q*y=m23+(if l=0 then w*r23 else 0)):
    u^2*x^2+v^2*y^2=momentShift l w:=by
  have H:u*p*(x-y)=m23+(if l=0 then w*r23 else 0):=by linear_combination F-y*O
  have K:(u*p)^2=(v*q)^2:=by linear_combination (u*p-v*q)*O
  unfold momentShift;field_simp [(p2 l).ne',(p3 l).ne'];rw [←A,←B,←E,←H];linear_combination -u^2*(x-y)^2*K

theorem unit_shift (l:ℕ)(w:ℝ):unitMoment l w=singletWeight l+
    (if l=0 then w*(138240/49)+w^2*(597196800/343) else 0):=by
  unfold unitMoment momentShift singletWeight;rw [quantum]
  by_cases z:l=0
  · subst l;norm_num [common,TwistFour.fac,Nat.factorial,a2,a3,m22,m23,r22,r23];ring
  · simp [z];ring

#print axioms scaled_ancestor
#print axioms projections
#print axioms projected_square
#print axioms unit_shift
end AdS5CFT4.SUSY.MixedString
