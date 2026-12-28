import AdS5CFT4.Protected.MixedKKHookFischer
import AdS5CFT4.Protected.RoundFiveRaisedPair
/-! The actual spherical-measure connection for the complete arbitrary
external-R-polarized vector exchange. The transverse hook representative
is derived from the original angular current against *every* harmonic,
radial-transverse and divergence-free polynomial vector test. Both
complex Gaussian and the original compact real sphere measures are
proved, not fitted by comparing a selected polarization. -/
noncomputable section
namespace AdS5CFT4.Protected.MixedExchange.HookProjection
open KK.Polarization RoundFive MvPolynomial Finset
open RoundFive.GeneralMoment MixedExchange.VectorVertex AdS5CFT4.Perturbative.BargmannTransport
open scoped ComplexConjugate
open MeasureTheory
def spherePair(V F:VPoly):ℂ:=∑i:Axis,∫s:S,conj (eval (real6 s) (V i))*eval (real6 s) (F i) ∂angular
lemma sphere_pair(m:ℕ)(V F:VPoly)(H:∀i,(V i).IsHomogeneous m)(L:∀i,lap (V i)=0)(HG:∀i,(F i).IsHomogeneous m):
 spherePair V F=(harmonicScale m:ℂ)*pairing V F:=by
 unfold spherePair pairing
 simp_rw [measured_harmonic m _ _ (H _) (HG _) (L _),←Finset.mul_sum]
lemma null_bar{v:Six}(h:scalar v v=0):scalar (bar v) (bar v)=0:=by rw [barScalar,h,map_zero]
/-- Exact ordinary round sphere metric on arbitrary projected
external R polarizations, with the trace/divergence subtraction. -/
theorem all_sphere(k:ℕ)(u v w z:Six)(hv:scalar v v=0)(hw:scalar w w=0):
 spherePair (projected k (bar v) (bar u)) (projected k w z)=
 (harmonicScale (k+2):ℂ)*(((k:ℂ)+3)*((k+1).factorial:ℂ))*scalar w v^(k+1)*
 (scalar u z*scalar w v-scalar u w*scalar z v-((k:ℂ)+1)*scalar w z/((k:ℂ)+5)*scalar u v):=by
 rw [sphere_pair (k+2) _ _ (projected_hom k _ _) (harmonic k _ _ (null_bar hv)) (projected_hom k _ _),all_fischer k u v w z hv hw]
 ring
-- The raw derivative source before its radial term, with conjugated
-- polarizations so it appears in the first slot of the Hermitian pair.
def sourcePoly(k:ℕ)(u v:Six)(i:Axis):P:=C (2*bar u i)*(lin (bar u)*lin (bar v)^(k+3))
lemma source_hom(k:ℕ)(u v:Six)(i:Axis):(sourcePoly k u v i).IsHomogeneous (k+4):=by
 unfold sourcePoly
 have H:=(lin_hom (bar u)).mul ((lin_hom (bar v)).pow (k+3))
 exact (show (lin (bar u)*lin (bar v)^(k+3)).IsHomogeneous (k+4) by convert H using 1 <;>omega).C_mul _
lemma source_lap(k:ℕ)(u v:Six)(hv:scalar v v=0)(i:Axis):
 lap (sourcePoly k u v i)=C (4*((k:ℂ)+3)*conj (scalar u v)*bar u i)*lin (bar v)^(k+2):=by
 unfold sourcePoly
 rw [C_mul',map_smul,show lin (bar u)*lin (bar v)^(k+3)=mark (k+2) (bar u) (bar v) from rfl,marked_lap (k+2) _ _ (null_bar hv)]
 simp only [Algebra.smul_def,MvPolynomial.algebraMap_eq,Nat.cast_add,Nat.cast_ofNat,barScalar]
 rw [←mul_assoc,←map_mul]
 congr 2;ring
lemma bar_real(u:Six)(s:S):conj (scalar (bar u) (real6 s))=scalar u (real6 s):=by
 unfold scalar bar;simp only [map_sum,map_mul,Complex.conj_conj,real6_conj]
lemma conjugate_source(k:ℕ)(u v:Six)(i:Axis)(s:S):
 conj (eval (real6 s) (sourcePoly k u v i))=2*u i*RoundFive.harmonic u s*RoundFive.harmonic v s^(k+3):=by
 unfold sourcePoly RoundFive.harmonic
 simp only [map_mul,map_pow,eval_C,read_lin,bar_real,bar,Complex.conj_conj,map_ofNat]
 ring
def actualIntegrand(k:ℕ)(u v:Six)(F:VPoly)(s:S):ℂ:=
 RoundFive.harmonic v s^(k+3)*scalar (grad2 u (real6 s)) (fun i=>eval (real6 s) (F i))
def angularSource(k:ℕ)(u v:Six)(F:VPoly):ℂ:=∫s:S,actualIntegrand k u v F s ∂angular
lemma radial_read(F:VPoly)(rad:radial F=0)(s:S):
 scalar (real6 s) (fun i=>eval (real6 s) (F i))=0:=by
 have E:=congrArg (eval (real6 s)) rad
 simp only [radial,map_sum,map_mul,eval_X,map_zero] at E
 exact E
lemma integrand_read(k:ℕ)(u v:Six)(F:VPoly)(rad:radial F=0)(s:S):
 actualIntegrand k u v F s=∑i:Axis,conj (eval (real6 s) (sourcePoly k u v i))*eval (real6 s) (F i):=by
 unfold actualIntegrand grad2
 rw [dot_smul,dot_diff,dot_smul,radial_read F rad s,mul_zero,sub_zero]
 simp only [conjugate_source]
 change RoundFive.harmonic v s^(k+3)*(2*RoundFive.harmonic u s*∑i:Axis,u i*eval (real6 s) (F i))=_
 rw [←mul_assoc,Finset.mul_sum]
 apply sum_congr rfl;intro i _;ring
lemma source_pair(k:ℕ)(u v:Six)(hv:scalar v v=0)(F:VPoly)(HF:∀i,(F i).IsHomogeneous (k+2))
 (L:∀i,lap (F i)=0)(T:radial F=0):angularSource k u v F=
 (harmonicScale (k+3):ℂ)/2*(4*((k:ℂ)+3)*scalar u v*((k+2).factorial:ℂ))*dotEval u v F:=by
 unfold angularSource
 simp_rw [integrand_read k u v F T]
 have H(i:Axis):Integrable (fun s:S=>conj (eval (real6 s) (sourcePoly k u v i))*eval (real6 s) (F i)) angular:=by
   have A:(fun s:S=>conj (eval (real6 s) (sourcePoly k u v i))*eval (real6 s) (F i))=
     fun s:S=>conj (evalCF (sourcePoly k u v i) s)*evalCF (F i) s:=by funext s;simp only [evalCF_at]
   rw [A]
   exact ((Complex.continuous_conj.comp (evalCF (sourcePoly k u v i)).continuous).mul (evalCF (F i)).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
 rw [integral_finsetSum _ (fun i _=>H i)]
 simp_rw [raised_mirror (k+2) _ _ (HF _) (source_hom k u v _) (L _),source_lap k u v hv,scale_left,reproduce (k+2) v _ (HF _)]
 simp only [←mul_sum,bar]
 have E(i:Axis):conj (4*((k:ℂ)+3)*conj (scalar u v)*conj (u i))*(((k+2).factorial:ℂ)*eval v (F i))=
   (4*((k:ℂ)+3)*scalar u v*((k+2).factorial:ℂ))*(u i*eval v (F i)) :=by
    simp only [map_mul,map_add,map_natCast,Complex.conj_conj]
    rw [show conj (4:ℂ)=4 by rw [←Complex.ofReal_ofNat,Complex.conj_ofReal],
      show conj (3:ℂ)=3 by rw [←Complex.ofReal_ofNat,Complex.conj_ofReal]]
    ring
 -- Consolidate the common normalization outside the actual six-sum.
 simp_rw [E,←mul_sum]
 unfold dotEval
 ring
lemma scale_step(k:ℕ):
 (harmonicScale (k+3):ℂ)/2*(4*((k:ℂ)+3)*((k+2).factorial:ℂ))=
 (((k:ℂ)+2)/((k:ℂ)+5))*(harmonicScale (k+2):ℂ)*(((k:ℂ)+3)*((k+1).factorial:ℂ)):=by
 have A:((k+4).factorial:ℂ)≠0:=by positivity
 have B:((k:ℂ)+5)≠0:=by exact_mod_cast (show k+5≠0 by omega)
 have D:(2:ℂ)^k≠0:=pow_ne_zero _ (by norm_num)
 have H:(harmonicScale (k+3):ℂ)=(harmonicScale (k+2):ℂ)/(2*((k:ℂ)+5)):=by
   unfold harmonicScale
   push_cast
   rw [show k+3+2=k+4+1 by omega,Nat.factorial_succ (k+4)]
   push_cast
   simp only [pow_succ]
   field_simp [A,B,D] <;>ring
   have B':5+(k:ℂ)≠0:=by simpa [add_comm] using B
   field_simp [B'] <;>ring
 rw [H,show k+2=k+1+1 by omega,Nat.factorial_succ (k+1)]
 push_cast
 field_simp [B] <;>ring
/-- Actual angular derivative current represented by the corrected
hook against every transverse harmonic polynomial test. No omitted
trace or restricted mutually orthogonal pair. -/
theorem measured_source(k:ℕ)(u v:Six)(hv:scalar v v=0)(F:VPoly)(HF:∀i,(F i).IsHomogeneous (k+2))
 (L:∀i,lap (F i)=0)(T:radial F=0)(V:div F=0):angularSource k u v F=
 (((k:ℂ)+2)/((k:ℂ)+5))*scalar u v*spherePair (projected k (bar v) (bar u)) F:=by
 rw [source_pair k u v hv F HF L T,sphere_pair (k+2) _ _ (projected_hom k _ _) (harmonic k _ _ (null_bar hv)) HF,
 projected_pair k v u F HF T L V]
 have E:=scale_step k
 linear_combination scalar u v*dotEval u v F*E
end AdS5CFT4.Protected.MixedExchange.HookProjection
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.all_sphere
#print axioms AdS5CFT4.Protected.MixedExchange.HookProjection.measured_source
