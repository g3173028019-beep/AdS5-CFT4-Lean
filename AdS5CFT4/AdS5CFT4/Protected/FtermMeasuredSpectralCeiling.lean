import AdS5CFT4.Protected.FtermMeasuredHessianBound
noncomputable section
namespace AdS5CFT4.Protected.FtermBound
open Finset MvPolynomial Gaussian
open AdS5CFT4.Perturbative.HolomorphicFterm
open scoped Classical
variable {F ι:Type*} [Fintype F] [LinearOrder F] [Fintype ι] [DecidableEq ι]
abbrev Cut (F ι:Type*) [LinearOrder F]:=Gen F ι×ι×Bool
/-- True two ordered coordinate indices of the original commutator derivative. -/
def cut (q:Cut F ι):Coord F ι×Coord F ι:=
 match q.2.2 with
 | true=>((q.1.1.val.1,q.1.2.1,q.2.1),(q.1.1.val.2,q.2.1,q.1.2.2))
 | false=>((q.1.1.val.2,q.1.2.1,q.2.1),(q.1.1.val.1,q.2.1,q.1.2.2))
lemma actual_cut_injective:Function.Injective (cut (F:=F) (ι:=ι)):=by
 rintro ⟨⟨⟨⟨a,b⟩,hab⟩,i,j⟩,k,v⟩ ⟨⟨⟨⟨a',b'⟩,hab'⟩,i',j'⟩,k',v'⟩ E
 cases v <;> cases v' <;>simp only [cut,Prod.mk.injEq] at E
 · rcases E with ⟨⟨rfl,rfl,rfl⟩,⟨rfl,_,rfl⟩⟩;rfl
 · rcases E with ⟨⟨E0,_,_⟩,⟨E1,_,_⟩⟩;subst a';subst b';exact (lt_asymm hab hab').elim
 · rcases E with ⟨⟨E0,_,_⟩,⟨E1,_,_⟩⟩;subst a';subst b';exact (lt_asymm hab hab').elim
 · rcases E with ⟨⟨rfl,rfl,rfl⟩,⟨rfl,_,rfl⟩⟩;rfl
def deriv2(P:Poly F ι)(q:Coord F ι×Coord F ι):Poly F ι:=pderiv q.2 (pderiv q.1 P)
def w2(P:Poly F ι)(q:Coord F ι×Coord F ι):ℝ:=(inner (deriv2 P q) (deriv2 P q)).re
lemma w2_nonneg(P:Poly F ι)(q:Coord F ι×Coord F ι):0≤w2 P q:=gaussian_nonneg _
lemma actual_low_cut(P:Poly F ι)(e:Gen F ι):low e P=∑k:ι,(deriv2 P (cut (e,k,true))-deriv2 P (cut (e,k,false))):=rfl
lemma actual_cut_bound(P:Poly F ι):
 (∑e:Gen F ι,∑k:ι,(w2 P (cut (e,k,true))+w2 P (cut (e,k,false))))≤∑a:Coord F ι,∑b:Coord F ι,w2 P (a,b):=by
 have E:(∑q:Cut F ι,w2 P (cut q))≤∑q:Coord F ι×Coord F ι,w2 P q:=by
  calc
   _=∑q∈univ.image (cut (F:=F) (ι:=ι)),w2 P q:=by
    rw [Finset.sum_image (fun a _ b _ h=>actual_cut_injective h)]
   _≤_:=sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun q _ _=>w2_nonneg P q)
 simpa only [Fintype.sum_prod_type,Fintype.sum_bool,add_comm] using E
lemma actual_cut_packet(P:Poly F ι)(e:Gen F ι):
 (inner (low e P) (low e P)).re≤2*(Fintype.card ι:ℝ)*(∑k:ι,(w2 P (cut (e,k,true))+w2 P (cut (e,k,false)))):=by
 rw [actual_low_cut]
 exact actual_signed_packet_bound _ _
/-- Full real measured one-loop quadratic-form ceiling, including nonplanar cuts. -/
theorem actual_spectral_ceiling{l:ℕ}(P:Poly F ι)(HP:P.IsHomogeneous l):
 0≤(inner (H P) P).re∧(inner (H P) P).re≤2*(Fintype.card ι:ℝ)*((l-1:ℕ):ℝ)*(l:ℝ)*(inner P P).re:=by
 rw [actual_gram,Complex.re_sum]
 constructor
 · exact sum_nonneg (fun _ _=>gaussian_nonneg _)
 · have E:=congrArg Complex.re (flat_second_euler P HP)
   simp only [Complex.re_sum,Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,zero_mul,mul_zero,sub_zero,add_zero] at E
   have A:=actual_cut_bound P
   change (∑e:Gen F ι,∑k:ι,(w2 P (cut (e,k,true))+w2 P (cut (e,k,false))))≤(∑a:Coord F ι,∑b:Coord F ι,(inner (pderiv b (pderiv a P)) (pderiv b (pderiv a P))).re) at A
   rw [E] at A
   calc
    _≤∑e:Gen F ι,2*(Fintype.card ι:ℝ)*(∑k:ι,(w2 P (cut (e,k,true))+w2 P (cut (e,k,false)))):=sum_le_sum (fun e _=>actual_cut_packet P e)
    _=2*(Fintype.card ι:ℝ)*(∑e:Gen F ι,∑k:ι,(w2 P (cut (e,k,true))+w2 P (cut (e,k,false)))):=by rw [mul_sum]
    _≤2*(Fintype.card ι:ℝ)*(((l-1:ℕ):ℝ)*(l:ℝ)*(inner P P).re):=mul_le_mul_of_nonneg_left A (by positivity)
    _=_:=by ring
#print axioms actual_cut_injective
#print axioms actual_cut_packet
#print axioms actual_spectral_ceiling
end AdS5CFT4.Protected.FtermBound
