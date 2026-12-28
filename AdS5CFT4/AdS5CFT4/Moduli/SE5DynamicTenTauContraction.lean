import AdS5CFT4.Moduli.RomansSE5PageVacuum
noncomputable section
namespace AdS5CFT4.Moduli.SE5DynamicTenTauContraction
open Matrix Finset Complex Real AdS5CFT4.Moduli.RomansSE5
open scoped BigOperators Matrix
abbrev E:=Fin 5
abbrev Slot:=Sum E I
abbrev ExtMode:=E→ℂ
def eSign(i:E):ℝ:=if i=0 then -1 else 1
def invE(w:ℝ)(i:E):ℝ:=w*eSign i
def invI(w:ℝ)(i:I):ℝ:=if i=4 then w else 1/w
def invG(w:ℝ):Slot→ℝ:=Sum.elim (invE w) (invI w)
def metG(w:ℝ):Slot→ℝ:=Sum.elim (fun i=>eSign i/w) (fun i=>if i=4 then 1/w else w)
lemma actual_inverse_component(w:ℝ)(hw:0<w)(j:Slot):metG w j*invG w j=1:=by
 cases j with
 | inl a => change eSign a/w*(w*eSign a)=1;unfold eSign;by_cases h:a=0 <;>simp [h] <;>field_simp [hw.ne']
 | inr a => change (if a=4 then 1/w else w)*(if a=4 then w else 1/w)=1;by_cases h:a=4 <;>simp [h] <;>field_simp [hw.ne']
lemma actual_warp_det(w:ℝ)(hw:0<w):(Matrix.diagonal (metG w)).det= -(1/w)^2:=by
 rw [Matrix.det_diagonal,Fintype.prod_sum_type]
 norm_num [metG,eSign,Fin.prod_univ_succ] <;>field_simp [hw.ne'] <;>ring
lemma actual_warp_volume(w:ℝ)(hw:0<w):sqrt |(Matrix.diagonal (metG w)).det|=1/w:=by
 rw [actual_warp_det w hw,abs_neg,abs_of_nonneg (sq_nonneg _),Real.sqrt_sq (by positivity)]
def angular2(p:ℂ)(a b:I):ℝ:=2*(p.re*omR a b-p.im*omI a b)
def angular3(p:ℂ)(a b c:I):ℝ:=three (angular2 p) a b c
def rePair(p q:ℂ):ℝ:=p.re*q.re+p.im*q.im
def pair2(w:ℝ)(p q:ℂ):ℝ:=∑a:I,∑b:I,invI w a*invI w b*angular2 p a b*angular2 q a b
def pair3(w:ℝ)(p q:ℂ):ℝ:=∑a:I,∑b:I,∑c:I,invI w a*invI w b*invI w c*angular3 p a b c*angular3 q a b c
lemma actual_angular2(w:ℝ)(hw:0<w)(p q:ℂ):pair2 w p q=16*rePair p q/w^2:=by
 norm_num [pair2,invI,angular2,omR,omI,two,e,rePair,Fin.sum_univ_succ] <;>field_simp [hw.ne'] <;>ring
lemma actual_angular3(w:ℝ)(hw:0<w)(p q:ℂ):pair3 w p q=48*rePair p q/w:=by
 norm_num [pair3,invI,angular3,three,angular2,omR,omI,two,e,rePair,Fin.sum_univ_succ] <;>field_simp [hw.ne'] <;>ring
def G(A:ExtMode)(p:ℂ):Slot→Slot→Slot→ℝ
 | .inl μ,.inr a,.inr b=>angular2 (A μ) a b
 | .inr a,.inl μ,.inr b=> -angular2 (A μ) a b
 | .inr a,.inr b,.inl μ=>angular2 (A μ) a b
 | .inr a,.inr b,.inr c=>angular3 p a b c
 | _,_,_=>0
def raw(w:ℝ)(A B:ExtMode)(p q:ℂ):ℝ:=∑i:Slot,∑j:Slot,∑k:Slot,invG w i*invG w j*invG w k*G A p i j k*G B q i j k
def mixed(w:ℝ)(A B:ExtMode):ℝ:=∑μ:E,∑a:I,∑b:I,invE w μ*invI w a*invI w b*angular2 (A μ) a b*angular2 (B μ) a b
lemma actual_raw_split(w:ℝ)(A B:ExtMode)(p q:ℂ):raw w A B p q=3*mixed w A B+pair3 w p q:=by
 unfold raw
 simp_rw [Fintype.sum_sum_type,invG,Sum.elim_inl,Sum.elim_inr,G]
 simp only [mul_zero,zero_mul,Finset.sum_const_zero,zero_add,add_zero,sum_add_distrib]
 have X:(∑a:I,∑μ:E,∑b:I,invI w a*invE w μ*invI w b*(-angular2 (A μ) a b)*(-angular2 (B μ) a b))=mixed w A B:=by
  rw [sum_comm];unfold mixed
  apply sum_congr rfl;intro μ _;apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
 have Y:(∑a:I,∑b:I,∑μ:E,invI w a*invI w b*invE w μ*angular2 (A μ) a b*angular2 (B μ) a b)=mixed w A B:=by
  have E(a:I):(∑b:I,∑μ:E,invI w a*invI w b*invE w μ*angular2 (A μ) a b*angular2 (B μ) a b)=∑μ:E,∑b:I,invI w a*invI w b*invE w μ*angular2 (A μ) a b*angular2 (B μ) a b:=sum_comm
  simp_rw [E];rw [sum_comm];unfold mixed
  apply sum_congr rfl;intro μ _;apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
 rw [X,Y]
 change mixed w A B+(mixed w A B+(mixed w A B+pair3 w p q))=3*mixed w A B+pair3 w p q
 ring
lemma actual_mixed_pair(w:ℝ)(hw:0<w)(A B:ExtMode):mixed w A B=16/w*(∑μ:E,eSign μ*rePair (A μ) (B μ)):=by
 unfold mixed
 have H(μ:E):(∑a:I,∑b:I,invE w μ*invI w a*invI w b*angular2 (A μ) a b*angular2 (B μ) a b)=invE w μ*pair2 w (A μ) (B μ):=by
  unfold pair2;simp_rw [mul_sum];apply sum_congr rfl;intro a _;apply sum_congr rfl;intro b _;ring
 simp_rw [H,actual_angular2 w hw,invE,mul_sum]
 apply sum_congr rfl;intro μ _;field_simp [hw.ne'] <;>ring
theorem actual_full_pair(w:ℝ)(hw:0<w)(A B:ExtMode)(p q:ℂ):raw w A B p q=48/w*((∑μ:E,eSign μ*rePair (A μ) (B μ))+rePair p q):=by
 rw [actual_raw_split,actual_mixed_pair w hw,actual_angular3 w hw];ring
#print axioms actual_inverse_component
#print axioms actual_warp_det
#print axioms actual_warp_volume
#print axioms actual_angular2
#print axioms actual_angular3
#print axioms actual_raw_split
#print axioms actual_full_pair
end AdS5CFT4.Moduli.SE5DynamicTenTauContraction
