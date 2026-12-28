import AdS5CFT4.Gauge.HTLPhysical
/-! The sign and size of the actual soft spacelike retarded discontinuity.
In the mostly-minus convention used here Π_T=−Π^{11}; Π^{00} and Π_T hence
carry opposite imaginary signs at positive ω inside the light cone. No
magnetic collision width or nonperturbative damping rate is asserted. -/
noncomputable section
namespace AdS5CFT4.Gauge.HTL
open Real Complex Filter Set
open scoped Topology
def boundaryR(w k:ℝ):ℂ:=(((Real.log (w+k)-Real.log (k-w):ℝ):ℂ)-π*Complex.I)/(2*(k:ℂ))
def boundary00(g T:ℝ)(N:ℕ)(w k:ℝ):ℂ:=2*(coeff g T N:ℂ)*(1-(w:ℂ)*boundaryR w k)
def boundaryT(g T:ℝ)(N:ℕ)(w k:ℝ):ℂ:=-(coeff g T N:ℂ)*((((w:ℂ)^2-(k:ℂ)^2)/(k:ℂ)^2)*((w:ℂ)*boundaryR w k-1)-1)

theorem actual_boundary00 (g T:ℝ)(N:ℕ){w k:ℝ}(kp:0<k)(p:-k<w)(q:w<k):
    Tendsto (fun ε=>Pi00 g T N (freq w ε) k) (𝓝[>] (0:ℝ)) (𝓝 (boundary00 g T N w k)):=by
  have E:=(( (freq_limit w).mul (retarded_r0 kp p q)).const_sub 1).const_mul (2*(coeff g T N:ℂ))
  apply (show Tendsto (fun ε=>2*(coeff g T N:ℂ)*(1-freq w ε*R0 (freq w ε) k))
    (𝓝[>] (0:ℝ)) (𝓝 (boundary00 g T N w k)) from E).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (h:0<ε)
  rw [Pi00,time_exact (freq_pos w h) kp];ring

theorem actual_boundaryT (g T:ℝ)(N:ℕ){w k:ℝ}(kp:0<k)(p:-k<w)(q:w<k):
    Tendsto (fun ε=>PiT g T N (freq w ε) k) (𝓝[>] (0:ℝ)) (𝓝 (boundaryT g T N w k)):=by
  have W:=freq_limit w;have R:=retarded_r0 kp p q
  have A:=((W.pow 2).sub_const ((k:ℂ)^2)).div_const ((k:ℂ)^2)
  have B:=(W.mul R).sub_const 1
  have E:=((A.mul B).sub_const 1).const_mul (-(coeff g T N:ℂ))
  apply (show Tendsto (fun ε=>-(coeff g T N:ℂ)*(((freq w ε)^2-(k:ℂ)^2)/(k:ℂ)^2*(freq w ε*R0 (freq w ε) k-1)-1))
    (𝓝[>] (0:ℝ)) (𝓝 (boundaryT g T N w k)) from E).congr'
  filter_upwards [self_mem_nhdsWithin] with ε (h:0<ε)
  rw [PiT,trans_exact (freq_pos w h) kp]

theorem damping_im {T:ℝ}(Tp:0<T)(g:ℝ)(N:ℕ){w k:ℝ}(kp:0<k):
    (boundary00 g T N w k).im= g^2*(N:ℝ)*T^2*π*w/k ∧
    (boundaryT g T N w k).im= -g^2*(N:ℝ)*T^2*(1-w^2/k^2)*π*w/(2*k):=by
  have A:(boundaryR w k).im= -π/(2*k):=by
    unfold boundaryR
    simp [Complex.mul_im,Complex.div_im,Complex.normSq_apply,Complex.mul_re]
    field_simp [kp.ne'] <;>ring
  have B:((w:ℂ)*boundaryR w k).im=w*(boundaryR w k).im:=by simp [Complex.mul_im]
  have D:(((w:ℂ)^2-(k:ℂ)^2)/(k:ℂ)^2)=(((w^2-k^2)/k^2:ℝ):ℂ):=by push_cast;rfl
  constructor
  · unfold boundary00
    rw [show (2*(coeff g T N:ℂ))=((2*coeff g T N:ℝ):ℂ) by push_cast;rfl]
    simp only [Complex.mul_im,Complex.sub_im,Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero,zero_sub,B,A]
    rw [coeff,hard_measure Tp];field_simp [kp.ne'] <;>ring
  · unfold boundaryT
    rw [D,←Complex.ofReal_neg]
    simp only [Complex.mul_im,Complex.sub_im,Complex.one_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero,sub_zero,B,A]
    rw [coeff,hard_measure Tp];field_simp [kp.ne'] <;>ring
#print axioms actual_boundary00
#print axioms actual_boundaryT
#print axioms damping_im
end AdS5CFT4.Gauge.HTL
