import AdS5CFT4.SUSY.LightconeTwistTwo
import AdS5CFT4.SUSY.BlockOPELimit
import AdS5CFT4.Protected.MixedKKSpinTwoThree

/-! The spin-two normalization in the crossed leading logarithm
is not the stripped Cartesian tensor coefficient itself. The
symmetric traceless projector is normalized with δ-subtraction
1/4 in four dimensions. Its angular polynomial is one fourth
of the normalized DO spin-two polynomial; the independent
stress three-point Witten coefficient gives the physical
planar calibration. This is isolated stress exchange only. -/
noncomputable section
namespace AdS5CFT4.SUSY.LightconeTwistTwo
open Finset Filter Real LorentzInversion
open scoped Topology

def stf (u:Fin 4→ℝ)(i j:Fin 4):ℝ:=u i*u j-(if i=j then 1 else 0)/4

theorem stress_contraction(u v:Fin 4→ℝ)
 (un:∑ i,u i^2=1)(vn:∑i,v i^2=1):
 ∑i:Fin 4,∑j:Fin 4,stf u i j*stf v i j=(∑i:Fin 4,u i*v i)^2-1/4:=by
 simp only [Fin.sum_univ_four] at un vn ⊢
 unfold stf
 norm_num
 linear_combination -un/4-vn/4

/-- On a regular Euclidean radial chart the plane angle has
2r η=z+w and r²=z w. The polynomial relation then continues
algebraically to the independent cross-ratio coordinates. -/
theorem angular_chart (u v:Fin 4→ℝ) (un:∑i,u i^2=1)(vn:∑i,v i^2=1)
 (r:ℝ)(z w:ℂ)(rad:(r:ℂ)^2=z*w)
 (dot:2*(r:ℂ)*(∑i:Fin 4,(u i*v i:ℝ):ℂ)=z+w):
 ((r^2*(∑i:Fin 4,∑j:Fin 4,stf u i j*stf v i j):ℝ):ℂ)=
  Blocks.angular 2 z w/4:=by
 rw [stress_contraction u v un vn]
 push_cast
 have D:=congrArg (fun a:ℂ=>a^2) dot
 unfold Blocks.angular
 norm_num [Finset.sum_range_succ] at *
 rw [←rad]
 linear_combination D/4-rad/2

/-- Independent IIB spin-two 222 three-point coupling, stripped
of its Cartesian STF tensor. Division by four is the actual
normalization of the DO spin-two primary angular polynomial. -/
def stressWeight(N:ℕ):ℝ:=AdS5CFT4.Protected.MixedExchange.SpinTwo.OPEsq N 0/4

theorem stressWeight_read(N:ℕ)(hn:0<N):stressWeight N=2/(45*(N:ℝ)^2):=by
 rw [stressWeight,AdS5CFT4.Protected.MixedExchange.SpinTwo.stress_read N hn]
 ring

theorem stress_gamma_read(N k:ℕ)(hn:0<N)(hk:0<k):
 leadingRead k 2 (stressWeight N)= -8/(3*(N:ℝ)^2*(height k*(height k-1))):=by
 rw [(three_selected k hk 0 0 (stressWeight N)).2.2,stressWeight_read N hn]
 have hn0:(N:ℝ)≠0:=by exact_mod_cast hn.ne'
 have hk0:0<height k-1:=by unfold height;linarith [show (0:ℝ)<(k:ℝ) by exact_mod_cast hk]
 field_simp [hn0,(height_pos k).ne',hk0.ne'] <;>ring

theorem stress_large_spin(N:ℕ)(hn:0<N):
 Tendsto (fun k:ℕ=>height k^2*leadingRead k 2 (stressWeight N)) atTop
  (𝓝 (-(8:ℝ)/(3*(N:ℝ)^2))):=by
 have H:=read_limit 2 (stressWeight N)
 rw [stressWeight_read N hn,log_weights.2.2] at H
 rw [stressWeight_read N hn]
 convert H using 1 <;>ring

#print axioms stress_contraction
#print axioms angular_chart
#print axioms stressWeight_read
#print axioms stress_gamma_read
#print axioms stress_large_spin
end AdS5CFT4.SUSY.LightconeTwistTwo
