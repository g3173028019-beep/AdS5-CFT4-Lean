import AdS5CFT4.Protected.GlobalLeadingSpinNormSum
import AdS5CFT4.Protected.NormalLinearIsometry
import AdS5CFT4.Protected.GlobalContactPrimaryFock
noncomputable section
namespace AdS5CFT4.Protected.GlobalLeadingSpin
open Finset Complex MvPolynomial
open AdS5CFT4.Protected.GlobalContactSpin
open AdS5CFT4.Protected.WickReal.Frame (inner_scalarL inner_scalarR)
open AdS5CFT4.Perturbative.BargmannTransport (inner_sum_left inner_sum_right)
open scoped Classical ComplexConjugate
abbrev Iℓ(l:ℕ):=Fin (l+1)
lemma mir_add{l:ℕ}(i:Iℓ l):(i:ℕ)+(mirror i:ℕ)=l:=by change (i:ℕ)+(l-i)=l;omega
lemma mir_mir{l:ℕ}(i:Iℓ l):mirror (mirror i)=i:=by ext;change l-(l-(i:ℕ))=(i:ℕ);omega
lemma mir_zero(l:ℕ):mirror (0:Iℓ l)=Fin.last l:=by ext;simp [mirror]
lemma mir_last(l:ℕ):mirror (Fin.last l)=0:=by ext;simp [mirror]
lemma wzero(h:ℕ):weight h 0=1:=by norm_num [weight,F,R,Nat.ascFactorial_zero]
def S(h j:ℕ):ℝ:=Real.sqrt (weight h j)
lemma spos(h j:ℕ):0<S h j:=Real.sqrt_pos.2 (wpos h j)
lemma ss(h j:ℕ):(S h j)^2=weight h j:=Real.sq_sqrt (wpos h j).le
lemma s0(h:ℕ):S h 0=1:=by rw [S,wzero,Real.sqrt_one]
def c(h l:ℕ)(i:Iℓ l):ℝ:=(-1:ℝ)^(i:ℕ)/(S h i*S h (mirror i))
def Q(h l:ℕ):P (Iℓ l):=∑ i:Iℓ l,C (c h l i:ℂ)*X i*X (mirror i)
lemma orig_coeff(h l:ℕ)(i:Iℓ l):pc (h+1) i (mirror i)*(S h i:ℂ)*(S h (mirror i):ℂ)=(c h l i:ℂ):=by
  have E(k:ℕ):((weight h k:ℝ):ℂ)=(k.factorial:ℂ)*rise (h+1) k:=by simp [weight,rise]
  have A(k:ℕ):(S h k:ℂ)^2=(weight h k:ℂ):=by exact_mod_cast ss h k
  rw [show pc (h+1) i (mirror i)=(-1:ℂ)^(i:ℕ)/((weight h i:ℂ)*(weight h (mirror i):ℂ)) by rw [E,E];unfold pc;ring]
  unfold c;push_cast
  rw [←A,←A]
  field_simp [show (S h i:ℂ)≠0 by exact_mod_cast (spos h i).ne',show (S h (mirror i):ℂ)≠0 by exact_mod_cast (spos h (mirror i)).ne'] <;>ring
theorem original_primary(h l:ℕ):primaryState (h+1) l (fun i=>(S h i:ℂ))=Q h l:=by
 unfold primaryState Q;apply sum_congr rfl;intro i _;rw [orig_coeff]
lemma c_sym(h l:ℕ)(he:Even l)(i:Iℓ l):c h l (mirror i)=c h l i:=by
 have E:=exchange_even (h+1) (i:ℕ) (mirror i:ℕ) (by simpa only [mir_add i] using he)
 have H:=orig_coeff h l i
 have J:=orig_coeff h l (mirror i)
 rw [mir_mir] at J
 exact_mod_cast (calc
  (c h l (mirror i):ℂ)=_:=J.symm
  _=_:=by rw [←E];ring
  _=_:=H)
lemma csq(h l:ℕ)(i:Iℓ l):(c h l i)^2=1/(weight h i*weight h (mirror i)):=by
 unfold c;rw [div_pow,mul_pow,ss,ss,←pow_mul,mul_comm (i:ℕ) 2,pow_mul];norm_num
lemma pairgram {l:ℕ}(i j a b:Iℓ l):Gaussian.inner ((X i:P (Iℓ l))*X j) (X a*X b)=
 (if i=a∧j=b then 1 else 0)+(if i=b∧j=a then 1 else 0):=by
 unfold Gaussian.inner;simpa [map_mul] using (IndependentLight.quadratic_entry_pair i j a b).2
lemma qrow(h l:ℕ)(i j:Iℓ l):Gaussian.inner (C (c h l i:ℂ)*X i*X (mirror i)) (C (c h l j:ℂ)*X j*X (mirror j))=
 (c h l i:ℂ)*(c h l j:ℂ)*((if i=j then 1 else 0)+(if mirror i=j then 1 else 0)):=by
 simp only [mul_assoc,inner_scalarL,inner_scalarR,pairgram,Complex.conj_ofReal]
 have E:(i=j∧mirror i=mirror j)↔i=j:=by constructor;exact And.left;intro H;subst j;exact ⟨rfl,rfl⟩
 have J:(i=mirror j∧mirror i=j)↔mirror i=j:=by constructor;exact And.right;intro H;refine ⟨?_,H⟩;rw [←H,mir_mir]
 simp only [E,J,Complex.conj_ofReal];ring
lemma row_sum(h l:ℕ)(he:Even l)(i:Iℓ l):
 (∑ j:Iℓ l,(c h l i:ℂ)*(c h l j:ℂ)*((if i=j then 1 else 0)+(if mirror i=j then 1 else 0)))=(2*(c h l i)^2:ℝ):=by
 simp_rw [mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]
 simp only [sum_ite_eq,mem_univ,ite_true,c_sym h l he]
 push_cast;ring
lemma csum(h l:ℕ):(∑ i:Iℓ l,(c h l i)^2)=normSum h l:=by
 simp_rw [csq]
 unfold normSum
 exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>1/(weight h i*weight h (l-i))) (l+1)
theorem actual_Gaussian_norm(h l:ℕ)(he:Even l):
 (Gaussian.inner (Q h l) (Q h l)).re=2*R (2*h+l) l/(F l*R h l^2):=by
 unfold Q
 simp only [inner_sum_left,inner_sum_right,qrow]
 rw [Finset.sum_comm]
 simp_rw [row_sum h l he]
 have E:((∑ i:Iℓ l,((2*(c h l i)^2:ℝ):ℂ))).re=2*normSum h l:=by
   rw [←Complex.ofReal_sum,Complex.ofReal_re,←mul_sum,csum]
 rw [E,norm_sum];ring
lemma c0(h l:ℕ):c h l (0:Iℓ l)=1/S h l:=by simp [c,mir_zero,s0]
def source(h l:ℕ):P (Iℓ l):=C ((S h l/F l:ℝ):ℂ)*X (Fin.last l)*X 0
lemma source_row(h l:ℕ)(i:Iℓ l):Gaussian.inner (C (c h l i:ℂ)*X i*X (mirror i)) (source h l)=
 (c h l i:ℂ)*(S h l/F l:ℝ)*((if i=Fin.last l then 1 else 0)+(if i=0 then 1 else 0)):=by
 unfold source
 simp only [mul_assoc,inner_scalarL,inner_scalarR,pairgram,Complex.conj_ofReal]
 have E:(i=Fin.last l∧mirror i=0)↔i=Fin.last l:=by constructor;exact And.left;intro H;subst i;exact ⟨rfl,mir_last l⟩
 have J:(i=0∧mirror i=Fin.last l)↔i=0:=by constructor;exact And.left;intro H;subst i;exact ⟨rfl,mir_zero l⟩
 simp only [E,J,Complex.conj_ofReal];ring
theorem actual_source(h l:ℕ)(he:Even l):Gaussian.inner (Q h l) (source h l)=((2/F l:ℝ):ℂ):=by
 unfold Q;rw [inner_sum_left];simp_rw [source_row,mul_add,mul_ite,mul_one,mul_zero,sum_add_distrib]
 simp only [sum_ite_eq,sum_ite_eq',mem_univ,ite_true,←mir_zero l,c_sym h l he,c0]
 push_cast;field_simp [show (S h l:ℂ)≠0 by exact_mod_cast (spos h l).ne',show (F l:ℂ)≠0 by exact_mod_cast (fpos l).ne'] <;>ring
theorem actual_unit_OPE(h l:ℕ)(he:Even l):
 Complex.normSq (Gaussian.inner (Q h l) (source h l))/(Gaussian.inner (Q h l) (Q h l)).re=
 2*R h l^2/(F l*R (2*h+l) l):=by
 rw [actual_source h l he,Complex.normSq_ofReal,actual_Gaussian_norm h l he]
 field_simp [(fpos l).ne',(rpos h l).ne',(rpos (2*h+l) l).ne'] <;>ring
#print axioms original_primary
#print axioms actual_Gaussian_norm
#print axioms actual_source
#print axioms actual_unit_OPE
end AdS5CFT4.Protected.GlobalLeadingSpin
