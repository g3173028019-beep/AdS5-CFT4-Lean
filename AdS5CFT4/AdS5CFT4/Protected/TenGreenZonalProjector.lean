import AdS5CFT4.Moduli.D3KKMomentTower
import AdS5CFT4.Protected.S5SpectralFischerDecomposition
import Mathlib.RingTheory.Ideal.Quotient.Basic

/-! Normalization of the actual S⁵ zonal kernel by reproducing every
harmonic of its degree in the original angular measure. The original
six-dimensional Gegenbauer polynomial is harmonic (not a monomial
stand-in); its leading Cartesian term reproduces the harmonic test
via the Gaussian Fischer pairing, and the exact radius-square trace
remainder has zero pairing by the actual adjoint Laplacian. -/
noncomputable section
namespace AdS5CFT4.Protected.TenGreen.Zonal
open AdS5CFT4.Moduli.Multipoles
open KK.Polarization RoundFive RoundFive.GeneralMoment MixedExchange MvPolynomial Finset
open MeasureTheory
open scoped BigOperators ComplexConjugate
def solid (v:Six)(k:ℕ):P:=Angular.G v k
def lead (v:Six)(k:ℕ):P:=C (((k:ℂ)+1)*(2:ℂ)^k)*lin v^k
theorem solid_hom (v:Six)(k:ℕ):(solid v k).IsHomogeneous k:=Angular.homogeneous_all v k
theorem solid_harm (v:Six)(k:ℕ):lap (solid v k)=0:=by
  rw [dlap]
  exact Angular.harmonic_all v k
theorem trace_remainder (v:Six)(k:ℕ):radiusSq∣solid v k-lead v k:=by
  let I:Ideal P:=Ideal.span {radiusSq}
  let f:=Ideal.Quotient.mk I
  have IZ:f radiusSq=0:=Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  have R:f (Angular.rad2 v)=0:=by
    change f (Angular.c0 v*radiusSq)=0
    rw [map_mul,IZ,mul_zero]
  have C0:Angular.linear v=lin v:=rfl
  have E:f (solid v k-lead v k)=0:=by
    unfold solid Angular.G lead
    rw [map_sub,Angular.gegen_natural,R,null_gegen,C0]
    simp only [map_mul,map_pow,map_add,map_natCast,map_one,map_ofNat,show C (((k:ℂ)+1)*(2:ℂ)^k) =
      ((k:P)+1)*2^k by simp [show C (2:ℂ)=(2:P) from map_ofNat _ 2]]
    rw [mul_pow];ring
  have H:solid v k-lead v k∈I:=Ideal.Quotient.eq_zero_iff_mem.mp E
  exact Ideal.mem_span_singleton.mp H
lemma bar_real (s:S):bar (real6 s)=real6 s:=by
  funext i;exact real6_conj i s
theorem actual_fischer_reproduce (s:S)(k:ℕ)(F:P)(HF:F.IsHomogeneous k)(L:lap F=0):
  Gaussian.inner (solid (real6 s) k) F=((k:ℂ)+1)*(2:ℂ)^k*(k.factorial:ℂ)*eval (real6 s) F:=by
  obtain ⟨g,hg⟩:=trace_remainder (real6 s) k
  have Q:=congrArg (fun X:P=>Gaussian.inner X F) hg
  rw [AdS5CFT4.Perturbative.BargmannTransport.inner_sub_left,lap_adj,L] at Q
  rw [show Gaussian.inner g (0:P)=0 by unfold Gaussian.inner; simp] at Q
  have E:Gaussian.inner (lead (real6 s) k) F=((k:ℂ)+1)*(2:ℂ)^k*(k.factorial:ℂ)*eval (real6 s) F:=by
    unfold lead
    rw [scale_left,show lin (real6 s)=lin (bar (real6 s)) by rw [bar_real],reproduce k (real6 s) F HF]
    simp only [map_mul,map_pow,map_add,map_natCast,map_one,map_ofNat]
    ring
  exact (sub_eq_zero.mp Q).trans E
/-- Reproduction with the *ordinary round measure* of volume π³. -/
theorem actual_zonal_reproduce (s:S)(k:ℕ)(F:P)(HF:F.IsHomogeneous k)(L:lap F=0):
   (∫t:S,conj (eval (real6 t) (solid (real6 s) k))*eval (real6 t) F ∂angular)=
      2*(Real.pi:ℂ)^3/((k:ℂ)+2)*eval (real6 s) F:=by
   rw [measured_harmonic k _ F (solid_hom _ _) HF (solid_harm _ _),actual_fischer_reproduce s k F HF L]
   unfold harmonicScale
   push_cast
   rw [Nat.factorial_succ (k+1),Nat.factorial_succ k]
   push_cast
   have K:(2:ℂ)^k≠0:=pow_ne_zero _ (by norm_num)
   have N:(k.factorial:ℂ)≠0:=by positivity
   have H:(k:ℂ)+1≠0:=by exact_mod_cast (show k+1≠0 by omega)
   have J:(k:ℂ)+2≠0:=by exact_mod_cast (show k+2≠0 by omega)
   have J':2+(k:ℂ)≠0:=by simpa [add_comm] using J
   field_simp [K,N,H,J,J']
   ring_nf
   field_simp [J,J']
   ring
def projector (s t:S)(k:ℕ):ℂ:=((k:ℂ)+2)/(2*(Real.pi:ℂ)^3)*eval (real6 t) (solid (real6 s) k)
lemma value_is_gegen (s t:S)(k:ℕ):
     eval (real6 t) (solid (real6 s) k)=gegen k (scalar (real6 s) (real6 t)) 1:=by
  unfold solid Angular.G
  rw [Angular.gegen_natural]
  have E:eval (real6 t) (Angular.linear (real6 s))=scalar (real6 s) (real6 t):=by
    simp [Angular.linear,Angular.xd,scalar]
  have F:eval (real6 t) (Angular.rad2 (real6 s))=1:=by
    change eval (real6 t) (C (∑i,(real6 s i)^2)*radiusSq)=1
    rw [map_mul,eval_C,S5Spectral.true_radius_eval,mul_one]
    simpa [radiusSq] using S5Spectral.true_radius_eval s
  rw [E,F]
theorem actual_projector (s:S)(k:ℕ)(F:P)(HF:F.IsHomogeneous k)(L:lap F=0):
    (∫t:S,conj (projector s t k)*eval (real6 t) F ∂angular)=eval (real6 s) F:=by
  have H:(Real.pi:ℂ)≠0:=by exact_mod_cast Real.pi_ne_zero
  have N:(k:ℂ)+2≠0:=by exact_mod_cast (show k+2≠0 by omega)
  have R:conj (((k:ℂ)+2)/(2*(Real.pi:ℂ)^3))=((k:ℂ)+2)/(2*(Real.pi:ℂ)^3):=by
    have E:=Complex.conj_ofReal (((k:ℝ)+2)/(2*Real.pi^3));push_cast at E;exact E
  simp only [projector,map_mul,R,mul_assoc]
  rw [integral_const_mul,actual_zonal_reproduce s k F HF L]
  field_simp [H,N]
#print axioms actual_zonal_reproduce
#print axioms actual_projector
#print axioms value_is_gegen
end AdS5CFT4.Protected.TenGreen.Zonal
