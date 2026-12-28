import AdS5CFT4.Protected.UnequalCollinearPrimary
import AdS5CFT4.Protected.IndependentLightGaussianQuadratic
import AdS5CFT4.Protected.NormalLinearIsometry
noncomputable section
namespace AdS5CFT4.Protected.UnequalCollinear
open Finset Complex MvPolynomial
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open scoped Classical ComplexConjugate
def u(d e:ℝ)(l k:ℕ):ℝ:=1/(w d k*w e (l-k))
lemma upos{d e:ℝ}(hd:0<d)(he:0<e)(l k:ℕ):0<u d e l k:=one_div_pos.mpr (mul_pos (wpos hd k) (wpos he (l-k)))
abbrev I(l:ℕ):=Fin (l+1)
abbrev Poly(l:ℕ):=MvPolynomial (Bool×I l) ℂ
def mir{l:ℕ}(i:I l):I l:=⟨l-i,by omega⟩
def amp(d e:ℝ)(l:ℕ)(i:I l):ℝ:=(-1:ℝ)^(i:ℕ)/Real.sqrt (w d i*w e (l-i))
lemma amp_from_primary{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ)(i:I l):amp d e l i=pc d e i (l-i)*Real.sqrt (w d i*w e (l-i)):=by
 let W:=w d (i:ℕ)*w e (l-i)
 let S:=Real.sqrt W
 have H:0<W:=mul_pos (wpos hd i) (wpos he (l-i))
 have T:S^2=W:=Real.sq_sqrt H.le
 have hS:S≠0:=(Real.sqrt_pos.2 H).ne'
 change (-1:ℝ)^(i:ℕ)/S=(-1:ℝ)^(i:ℕ)/W*S
 rw [←T];field_simp [hS] <;>ring
lemma amp_sq{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ)(i:I l):(amp d e l i)^2=u d e l i:=by
 have A:((-1:ℝ)^(i:ℕ))^2=1:=by rw [←pow_mul,mul_comm (i:ℕ) 2,pow_mul];norm_num
 rw [amp,div_pow,A,Real.sq_sqrt (mul_pos (wpos hd i) (wpos he (l-i))).le,u]
def mode(d e:ℝ)(l:ℕ)(i:I l):Poly l:=C (amp d e l i:ℂ)*X (false,i)*X (true,mir i)
lemma basePair{l:ℕ}(i j:I l):Gaussian.inner ((X (false,i):Poly l)*X (true,mir i)) (X (false,j)*X (true,mir j))=if i=j then 1 else 0:=by
 unfold Gaussian.inner
 by_cases H:i=j
 · subst j;simpa [map_mul] using (IndependentLight.quadratic_entry_pair (false,i) (true,mir i) (false,i) (true,mir i)).2
 · simpa [map_mul,H] using (IndependentLight.quadratic_entry_pair (false,i) (true,mir i) (false,j) (true,mir j)).2
lemma measured_mode{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ)(i j:I l):Gaussian.inner (mode d e l i) (mode d e l j)=if i=j then (u d e l i:ℂ) else 0:=by
 simp only [mode,mul_assoc,inner_scalarL,inner_scalarR,basePair,Complex.conj_ofReal]
 by_cases H:i=j
 · subst j;simp only [if_true,mul_one];exact_mod_cast (by rw [←pow_two,amp_sq hd he] : amp d e l i*amp d e l i=u d e l i)
 · simp [H]
def packet(d e:ℝ)(l:ℕ)(g:ℕ→ℝ):Poly l:=∑i:I l,C (g i:ℂ)*mode d e l i
/-- Original two-species Gaussian Gram: no identical-particle factor of two. -/
theorem actual_weighted{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ)(g h:ℕ→ℝ):
 Gaussian.inner (packet d e l g) (packet d e l h)=((∑i:I l,g i*h i*u d e l i:ℝ):ℂ):=by
 unfold packet
 simp only [inner_sum_left,inner_sum_right,inner_scalarL,inner_scalarR,Complex.conj_ofReal,measured_mode hd he]
 rw [Complex.ofReal_sum];apply sum_congr rfl;intro i _
 rw [sum_eq_single i]
 · simp;push_cast;ring
 · intro j _ hji;simp [hji,Ne.symm hji]
 · simp
def L(d:ℝ)(k:ℕ):ℝ:=(k:ℝ)*(d+k-1)
def R(e:ℝ)(l k:ℕ):ℝ:=((l:ℝ)-k)*(e+l-k-1)
lemma detailed{d e:ℝ}(hd:0<d)(he:0<e)(l k:ℕ)(hk:k<l):L d (k+1)*u d e l (k+1)=R e l k*u d e l k:=by
 have A:L d (k+1)=up d k:=by unfold L up;push_cast;ring
 have B:R e l k=up e (l-(k+1)):=by unfold R up;rw [Nat.cast_sub (by omega: k+1≤l)];push_cast;ring
 rw [A,B,u,u,show l-k=(l-(k+1))+1 by omega];simp only [w]
 field_simp [(wpos hd k).ne',(wpos he (l-(k+1))).ne',(up_pos hd k).ne',(up_pos he (l-(k+1))).ne'] <;>ring
theorem measured_shift{d e:ℝ}(hd:0<d)(he:0<e)(l:ℕ)(g:ℕ→ℝ):
 (∑k∈range (l+1),g k*(L d k*u d e l k))=∑k∈range (l+1),g (k+1)*(R e l k*u d e l k):=by
 rw [sum_range_succ' (f:=fun k=>g k*(L d k*u d e l k)),sum_range_succ (f:=fun k=>g (k+1)*(R e l k*u d e l k))]
 have Z0:L d 0=0:=by simp [L]
 have Zl:R e l l=0:=by simp [R]
 rw [Z0,Zl];simp only [mul_zero,zero_mul,add_zero,zero_add]
 apply sum_congr rfl;intro k hk
 apply congrArg (g (k+1)*·);exact detailed hd he l k (mem_range.mp hk)
#print axioms measured_mode
#print axioms actual_weighted
#print axioms measured_shift
end AdS5CFT4.Protected.UnequalCollinear
