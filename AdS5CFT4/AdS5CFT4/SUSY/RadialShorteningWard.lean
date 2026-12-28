import AdS5CFT4.SUSY.RadialShorteningMeasure

/-! Actual radial descendant reads from squared norms
and exact compact-energy shifts. Their two differential
Ward relations follow by true absolutely summable
spectral moments and termwise derivatives. They hold at
every positive radial time for the specified unitary
scalar-primary packet, with no upper energy truncation. -/
noncomputable section
namespace AdS5CFT4.SUSY.RadialShortening
open Super.Gap RadialSpectralInverse Real Filter Set
open scoped Topology InnerProductSpace
variable {V:Type*}[NormedAddCommGroup V][InnerProductSpace ℂ V]
variable {side:Bool}{R:Rep side V}{wall:ℝ}(d:Packet R wall)

def primaryRead(t:ℝ):ℝ:=laplace (mass d) t
def firstRead(t:ℝ):ℝ:=∑'n,firstWeight d n*exp (-t*(d.energy n+1/2))
def secondRead(t:ℝ):ℝ:=∑'n,secondWeight d n*exp (-t*(d.energy n+1))

theorem actual_primary_read {t:ℝ}(T:0<t):
    primaryRead d t=∑'n,primaryWeight d n*exp (-t*d.energy n):=by
  rw [primaryRead,←moment_zero,←actual_grouped_moment d 0 T]
  simp [seqMoment]

lemma firstRead_unshift(t:ℝ):
    exp (t/2)*firstRead d t=∑'n,firstWeight d n*exp (-t*d.energy n):=by
  unfold firstRead
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [←mul_assoc,mul_comm (exp (t/2)) (firstWeight d n),mul_assoc,←exp_add]
  congr 3
  ring

lemma secondRead_unshift(t:ℝ):
    exp t*secondRead d t=∑'n,secondWeight d n*exp (-t*d.energy n):=by
  unfold secondRead
  rw [←tsum_mul_left]
  apply tsum_congr
  intro n
  rw [←mul_assoc,mul_comm (exp t) (secondWeight d n),mul_assoc,←exp_add]
  congr 3
  ring

lemma first_cell_poly(n:ℕ)(t:ℝ):
    firstWeight d n*exp (-t*d.energy n)=(1/2:ℝ)*seqMoment d 1 t n-
      (wall/2)*seqMoment d 0 t n:=by
  rw [first_weight_read]
  unfold kappaRead seqMoment
  simp
  ring

lemma second_cell_poly(n:ℕ)(t:ℝ):
    secondWeight d n*exp (-t*d.energy n)=(1/4:ℝ)*seqMoment d 2 t n-
      ((2*wall+2)/4)*seqMoment d 1 t n+
      (wall*(wall+2)/4)*seqMoment d 0 t n:=by
  rw [second_weight_read]
  unfold kappaRead seqMoment
  simp
  ring

theorem actual_first_moments{t:ℝ}(T:0<t):
    exp (t/2)*firstRead d t=(moment (mass d) 1 t-wall*moment (mass d) 0 t)/2:=by
  rw [firstRead_unshift]
  simp_rw [first_cell_poly]
  rw [((seqMoment_summable d 1 T).mul_left (1/2:ℝ)).tsum_sub
    ((seqMoment_summable d 0 T).mul_left (wall/2)),tsum_mul_left,tsum_mul_left,
    actual_grouped_moment d 1 T,actual_grouped_moment d 0 T]
  ring

theorem actual_second_moments{t:ℝ}(T:0<t):
    exp t*secondRead d t=(moment (mass d) 2 t-(2*wall+2)*moment (mass d) 1 t+
      wall*(wall+2)*moment (mass d) 0 t)/4:=by
  rw [secondRead_unshift]
  simp_rw [second_cell_poly]
  have A:Summable (fun n=>(1/4:ℝ)*seqMoment d 2 t n):=(seqMoment_summable d 2 T).mul_left _
  have B:Summable (fun n=>((2*wall+2)/4)*seqMoment d 1 t n):=(seqMoment_summable d 1 T).mul_left _
  have C:Summable (fun n=>(wall*(wall+2)/4)*seqMoment d 0 t n):=(seqMoment_summable d 0 T).mul_left _
  rw [(A.sub B).tsum_add C,A.tsum_sub B,tsum_mul_left,tsum_mul_left,tsum_mul_left,
    actual_grouped_moment d 2 T,actual_grouped_moment d 1 T,actual_grouped_moment d 0 T]
  ring

lemma primary_derivative{t:ℝ}(T:0<t):
    HasDerivAt (primaryRead d) (-moment (mass d) 1 t) t:=by
  have H:=actual_moment_derivative (mass d) (mass_summable d) (mass_nonnegative_support d) 0 T
  rw [show moment (mass d) 0=primaryRead d by funext x;exact moment_zero _ _] at H
  exact H

lemma primary_second_derivative{t:ℝ}(T:0<t):
    HasDerivAt (deriv (primaryRead d)) (moment (mass d) 2 t) t:=by
  have H:=actual_moment_derivative (mass d) (mass_summable d) (mass_nonnegative_support d) 1 T
  have E:(fun u=>-moment (mass d) 1 u)=ᶠ[𝓝 t] deriv (primaryRead d):=by
    filter_upwards [Ioi_mem_nhds T] with u U
    exact (primary_derivative d U).deriv.symm
  have Z:HasDerivAt (fun u:ℝ=>-moment (mass d) 1 u) (moment (mass d) 2 t) t:=by
    convert H.neg using 1 <;> simp
  exact Z.congr_of_eventuallyEq E.symm

theorem actual_first_radial_Ward{t:ℝ}(T:0<t):
    exp (t/2)*firstRead d t=(-deriv (primaryRead d) t-wall*primaryRead d t)/2:=by
  rw [actual_first_moments d T,(primary_derivative d T).deriv,primaryRead, moment_zero]
  ring

theorem actual_second_radial_Ward{t:ℝ}(T:0<t):
    exp t*secondRead d t=(deriv (deriv (primaryRead d)) t+(2*wall+2)*deriv (primaryRead d) t+
      wall*(wall+2)*primaryRead d t)/4:=by
  rw [actual_second_moments d T,(primary_second_derivative d T).deriv,(primary_derivative d T).deriv,
    primaryRead,moment_zero]
  ring

#print axioms actual_primary_read
#print axioms actual_first_radial_Ward
#print axioms actual_second_radial_Ward
end AdS5CFT4.SUSY.RadialShortening
