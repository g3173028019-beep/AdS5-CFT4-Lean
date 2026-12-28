import AdS5CFT4.Moduli.D3VolumeWarpAnsatz
/-! Genuine spin-connection warp contribution on the independent
fixed-flux radial breathing geometry, in the local orthonormal
sphere coframe at its regular north pole. The metric and real
Christoffel derivatives come from the previously verified original
ten-dimensional metric, not from a stipulated fermion mass shift.
Intrinsic round-sphere covariant jets are retained separately. -/
noncomputable section
namespace AdS5CFT4.Protected.Dilatino.Breathing
open Real AdS5CFT4.Moduli.VolumeWarp
open AdS5CFT4.Moduli.Localized
open Ix

def logWarp(a b c:ℝ):Ix→ℝ
 | .r=>b
 | .x _=>a
 | .s _=>c

def frameInverse(A B C:ℝ→ℝ)(r:ℝ)(i:Ix):ℝ:=exp (-logWarp (A r) (B r) (C r) i)
def frameForward(A B C:ℝ→ℝ)(r:ℝ)(i:Ix):ℝ:=exp (logWarp (A r) (B r) (C r) i)

theorem actual_inverse_derivative{A B C:ℝ→ℝ}{r da db dc:ℝ}
 (dA:HasDerivAt A da r)(dB:HasDerivAt B db r)(dC:HasDerivAt C dc r)(i:Ix):
 HasDerivAt (fun t=>frameInverse A B C t i)
 (-logWarp da db dc i*frameInverse A B C r i) r:=by
 cases i
 · exact dB.neg.exp.congr_deriv (by simp [frameInverse,logWarp];ring)
 · exact dA.neg.exp.congr_deriv (by simp [frameInverse,logWarp];ring)
 · exact dC.neg.exp.congr_deriv (by simp [frameInverse,logWarp];ring)

/-- The mixed-index orthonormal connection from the tetrad postulate.
At the round-sphere chart origin all intrinsic angular first
metric jets vanish; only the original radial warps appear here. -/
def actualFrameGamma(A B C:ℝ→ℝ)(r:ℝ)(k i j:Ix):ℝ:=
 frameInverse A B C r k*frameForward A B C r i*
 ((if i=j then part k (fun t=>frameInverse A B C t j) r else 0)+
   connection A B C r i k j*frameInverse A B C r j)

def frameGamma(a b c da db dc:ℝ)(k i j:Ix):ℝ:=
 exp (-logWarp a b c k)*exp (logWarp a b c i)*
 ((if k=.r ∧ i=j then -logWarp da db dc j*exp (-logWarp a b c j) else 0)+
  Gamma a b c da db dc i k j*exp (-logWarp a b c j))

theorem actual_frame_read{A B C:ℝ→ℝ}{r da db dc:ℝ}
 (dA:HasDerivAt A da r)(dB:HasDerivAt B db r)(dC:HasDerivAt C dc r)(k i j:Ix):
 actualFrameGamma A B C r k i j=frameGamma (A r) (B r) (C r) da db dc k i j:=by
 unfold actualFrameGamma frameGamma frameForward part
 rw [actual_connection dA dB dC,(actual_inverse_derivative dA dB dC j).deriv]
 unfold frameInverse
 by_cases H:k=.r <;>by_cases J:i=j <;>simp [H,J]

def connectionSlots(b da dc:ℝ):Ix→Ix→Ix→ℝ
 | .x k,.x i,.r=>δ k i*exp (-b)*da
 | .x k,.r,.x j=> -eta k*δ k j*exp (-b)*da
 | .s k,.s i,.r=>δ k i*exp (-b)*dc
 | .s k,.r,.s j=> -δ k j*exp (-b)*dc
 | _,_,_=>0

lemma E_square(a:ℝ):E a=(exp a)^2:=by
 unfold E
 rw [←exp_natCast_mul]
 norm_num

theorem frame_slots(a b c da db dc:ℝ)(k i j:Ix):
 frameGamma a b c da db dc k i j=connectionSlots b da dc k i j:=by
 cases k <;>cases i <;>cases j <;>
   simp [frameGamma,connectionSlots,logWarp,AdS5CFT4.Moduli.VolumeWarp.Gamma,E_square,Real.exp_neg,δ]
 all_goals try split_ifs
 all_goals try simp_all
 all_goals try field_simp [exp_ne_zero a,exp_ne_zero b,exp_ne_zero c]
 all_goals ring

/-- Every genuine warp-dependent tetrad connection component. -/
theorem actual_warp_connection{A B C:ℝ→ℝ}{r da db dc:ℝ}
 (dA:HasDerivAt A da r)(dB:HasDerivAt B db r)(dC:HasDerivAt C dc r)(k i j:Ix):
 actualFrameGamma A B C r k i j=connectionSlots (B r) da dc k i j:=by
 rw [actual_frame_read dA dB dC,frame_slots]

#print axioms actual_inverse_derivative
#print axioms actual_warp_connection
end AdS5CFT4.Protected.Dilatino.Breathing
