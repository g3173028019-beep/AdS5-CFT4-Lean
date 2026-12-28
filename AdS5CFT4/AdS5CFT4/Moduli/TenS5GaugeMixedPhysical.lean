import AdS5CFT4.Moduli.TenS5GaugeMixedPrincipal
import AdS5CFT4.Moduli.TenS5ScalarMixedConstraint
noncomputable section
namespace AdS5CFT4.Moduli.GaugeMixedPhysical
open Matrix Finset AdS5CFT4.Gauge.KKNonAbelian
open GaugeMixedPrincipal ScalarMixedConstraint
open scoped Matrix BigOperators
variable {I H V:Type*}[Fintype I][DecidableEq I][Fintype H][Fintype V]
def pair(T:PMat I)(y W:I→ℝ):PMat I→ₗ[ℝ] ℝ where
  toFun M:=(T⁻¹*ᵥ(M*ᵥy))⬝ᵥW
  map_add' M N:=by simp only [Matrix.add_mulVec,Matrix.mulVec_add,add_dotProduct]
  map_smul' t M:=by simp only [Matrix.smul_mulVec,Matrix.mulVec_smul,smul_dotProduct,smul_eq_mul,RingHom.id_apply]
/-- True physical internal metric in the original DY coordinates.
Transpose is immaterial for symmetric T, and makes the row read explicit. -/
lemma actual_gram_read(T:PMat I)(a L:ℝ)(x W:I→ℝ):
 gram (fun i j=>L^2/a*T⁻¹ j i) x W=L^2/a*((T⁻¹*ᵥx)⬝ᵥW):=by
  unfold gram Matrix.mulVec dotProduct
  rw [sum_comm,mul_sum]
  apply sum_congr rfl;intro j _
  rw [sum_mul,mul_sum]
  apply sum_congr rfl;intro i _;ring
/-- K_{αβν} is the actual symmetric second coordinate derivative in
α,β of Bν=g Aν. First jet B=∂B=0. By actual_cross_hessian, the following
gram is each mixed metric Hessian (bilinear jet and polarization input). -/
def jet(T:PMat I)(a L:ℝ)(K:H→H→H→PMat I)(y:I→ℝ)(E:V→I→ℝ)(d e μ:H)(m:V):ℝ:=
 gram (fun i j=>L^2/a*T⁻¹ j i) (K d e μ*ᵥy) (E m)
lemma actual_jet(T:PMat I)(a L:ℝ)(K:H→H→H→PMat I)(y:I→ℝ)(E:V→I→ℝ)(d e μ:H)(m:V):
 jet T a L K y E d e μ m=L^2/a*pair T y (E m) (K d e μ):=by
 unfold jet;rw [actual_gram_read];rfl
def divF(q:H→H→ℝ)(K:H→H→H→PMat I)(μ:H):PMat I:=∑d:H,∑e:H,q d e•(K d e μ-K d μ e)
/-- True selected mixed original Einstein derivative-F coefficient.
Exterior inverse metric is q/a, internal arbitrary inverse v, a²=Δ. -/
theorem actual_physical_derivative(T:PMat I)(a L:ℝ)(an:a≠0)(y:I→ℝ)(ha:a^2=qWarp T y)
 (q:H→H→ℝ)(v:V→V→ℝ)(K:H→H→H→PMat I)(E:V→I→ℝ)(μ:H)(m:V):
 dRic (fun d e=>q d e/a) v (jet T a L K y E) (.inl μ) (.inr m) =
 -(L^2)*pair T y (E m) (divF q K μ)/(2*qWarp T y):=by
 rw [actual_mixed_Ricci_derivative,←ha]
 simp_rw [actual_jet]
 unfold divF
 simp only [map_sum,map_smul,map_sub,smul_eq_mul]
 let Z(d e k:H):ℝ:=pair T y (E m) (K d e k)
 change (∑d:H,∑e:H,q d e/a*(L^2/a*Z d μ e-L^2/a*Z d e μ)/2)=
   -(L^2)*(∑d:H,∑e:H,q d e*(Z d e μ-Z d μ e))/(2*a^2)
 calc
   _=∑d:H,∑e:H, (-(L^2)/(2*a^2))*(q d e*(Z d e μ-Z d μ e)):=by
     apply sum_congr rfl;intro d _;apply sum_congr rfl;intro e _
     field_simp [an] <;>ring
   _=(-(L^2)/(2*a^2))*(∑d:H,∑e:H,q d e*(Z d e μ-Z d μ e)):=by simp only [Finset.mul_sum]
   _=_:=by ring
/-- Actual combined mixed Ricci minus original F5 stress at matching
selected scalar jet. F5 contains F and DT but no ∂F, so its stress
is unchanged by K. The previously verified Codazzi and normal
orthonormal frame inputs are retained, not postulated EOM. -/
theorem actual_total(T P:PMat I)(hs:Tᵀ=T)(ps:Pᵀ=P)(hn:T.det≠0)(a L:ℝ)(an:a≠0)
 (y:I→ℝ)(ha:a^2=qWarp T y)(D:qWarp T y≠0)(E:Matrix I V ℝ)[DecidableEq V]
 (frame:E*Eᵀ=tangentQ T y)(q:H→H→ℝ)(v:V→V→ℝ)(K:H→H→H→PMat I)(μ:H)(m:V):
 (mixedRicci T P y (E.col m) E-rrMixed T P y (E.col m))+
 dRic (fun d e=>q d e/a) v (jet T a L K y (fun j=>E.col j)) (.inl μ) (.inr m)=
 pair T y (E.col m) (comm T P-L^2•divF q K μ)/(2*qWarp T y):=by
 rw [actual_mixed_residual T P hs ps hn y _ D E frame,actual_physical_derivative T a L an y ha q v K]
 simp only [map_sub,map_smul,smul_eq_mul]
 change pair T y (E.col m) (comm T P)/(2*qWarp T y)+_= _
 ring
/-- Genuine all-angle annihilator for the skew mixed physical matrix,
not the unconstrained matrix scalar ambiguity. Positive inverse is
standard actual SPD input. -/
theorem actual_skew_zero_iff(T M:PMat I)(sk:Mᵀ= -M)
 (pos:∀w:I→ℝ,w≠0→0<w⬝ᵥ(T⁻¹*ᵥw)):
 (∀y W:I→ℝ,y⬝ᵥy=1→y⬝ᵥW=0→pair T y W M=0)↔M=0:=by
 constructor
 · intro h
   have E(y:I→ℝ):y⬝ᵥ(M*ᵥy)=0:=by
     have Q:=Matrix.dotProduct_transpose_mulVec M y y
     rw [sk,Matrix.neg_mulVec,dotProduct_neg] at Q;linarith
   have Z(y:I→ℝ)(hy:y⬝ᵥy=1):M*ᵥy=0:=by
     have Q:=h y (M*ᵥy) hy (E y)
     change (T⁻¹*ᵥ(M*ᵥy))⬝ᵥ(M*ᵥy)=0 at Q
     by_contra n
     have W:=pos _ n
     rw [dotProduct_comm] at Q;linarith
   apply Matrix.ext_of_mulVec_single;intro i;rw [Matrix.zero_mulVec];apply Z
   simp [dotProduct,Pi.single_apply,mul_ite]
 · rintro rfl y W _ _;simp [pair]
/-- Independent original YM action row, with Hodge signs fixed by
* d *F = ∇^νF_{νμ}, **P=−P in Lorentzian 5d. For physical F=0,
weighted derivative equals T⁻¹DT⁻¹ and CS vanishes.
Here D is the original divergence (not DT); sign also follows directly
from δscalar=+Tr((T⁻¹P−PT⁻¹)δB)/2 and δgauge=−L²Tr(T⁻¹DT⁻¹δB)/2. -/
theorem actual_weighted_YM_iff(T P D:PMat I)(hn:T.det≠0)(L:ℝ):
 L^2•(T⁻¹*D*T⁻¹)=T⁻¹*P-P*T⁻¹ ↔ L^2•D=comm T P:=by
 have l:=Matrix.mul_nonsing_inv T (isUnit_iff_ne_zero.mpr hn)
 have r:=Matrix.nonsing_inv_mul T (isUnit_iff_ne_zero.mpr hn)
 have A(X:PMat I):T*(T⁻¹*X*T⁻¹)*T=X:=by
   calc _=(T*T⁻¹)*X*(T⁻¹*T):=by simp only [Matrix.mul_assoc]
     _=_:=by rw [l,r,one_mul,mul_one]
 have B:T*(T⁻¹*P-P*T⁻¹)*T=ScalarMixedConstraint.comm T P:=by
   calc _=(T*T⁻¹)*P*T-T*P*(T⁻¹*T):=by simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
     _=_:=by rw [l,r,one_mul,mul_one] <;> rfl
 have C:T⁻¹*ScalarMixedConstraint.comm T P*T⁻¹=T⁻¹*P-P*T⁻¹:=by
   unfold ScalarMixedConstraint.comm
   calc _=T⁻¹*P*(T*T⁻¹)-(T⁻¹*T)*P*T⁻¹:=by simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]
     _=_:=by rw [l,r,one_mul,mul_one]
 constructor
 · intro h
   have J:=congrArg (fun M:PMat I=>T*M*T) h
   change T*(L^2•(T⁻¹*D*T⁻¹))*T=T*(T⁻¹*P-P*T⁻¹)*T at J
   simpa only [Matrix.mul_smul,Matrix.smul_mul,A,B] using J
 · intro h
   have J:=congrArg (fun M:PMat I=>T⁻¹*M*T⁻¹) h
   change T⁻¹*(L^2•D)*T⁻¹=T⁻¹*ScalarMixedConstraint.comm T P*T⁻¹ at J
   simpa only [Matrix.mul_smul,Matrix.smul_mul,C] using J
#print axioms actual_gram_read
#print axioms actual_jet
#print axioms actual_physical_derivative
#print axioms actual_total
#print axioms actual_skew_zero_iff
#print axioms actual_weighted_YM_iff
end AdS5CFT4.Moduli.GaugeMixedPhysical
