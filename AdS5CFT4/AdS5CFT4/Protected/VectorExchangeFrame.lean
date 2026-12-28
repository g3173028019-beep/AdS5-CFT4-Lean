import AdS5CFT4.Protected.DerivativeContactKernel
/-! # Poincaré frame derivatives of the BF exchange primitives
An actual five-coordinate tangent segment is differentiated for every index.
In the frame eᵢ=z∂ᵢ the Levi-Civita correction on covectors is
δⱼ₀vᵢ−δᵢⱼv₀. The unit Busemann gradients satisfy H log K₁=v⊗v−g;
two distinct legs have dot product 1−2xₐᵦ²K₁(a)K₁(b). -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real Filter
abbrev I := Fin 5
abbrev P := I→ℝ
def del (i j:I):ℝ:=if i=j then 1 else 0
@[simp] lemma del_symm (i j:I):del i j=del j i:=by unfold del;split_ifs <;> grind
@[simp] lemma del_self (i:I):del i i=1:=by simp [del]
def seg (p:P) (i:I) (s:ℝ):P:=fun j=>p j+del j i*s
@[simp] lemma seg0 (p:P) (i:I):seg p i 0=p:=by funext j;simp [seg]
def Q (p a:P):=∑ i:I,(p i-a i)^2
def K (p a:P):=p 0/Q p a
def v (p a:P) (i:I):= del i 0-2*p 0*(p i-a i)/Q p a
def inner5 (x y:P):=∑ i:I,x i*y i
def dir (f:P→ℝ) (p:P) (i:I):=deriv (fun s=>f (seg p i s)) 0
def dcov (f:P→I→ℝ) (p:P) (i j:I):=p 0*dir (fun w=>f w j) p i+del j 0*f p i-del i j*f p 0

lemma qpos {p a:P} (hz:0<p 0) (ha:a 0=0):0<Q p a:=by
  have H:=Finset.single_le_sum (s:=Finset.univ) (fun (j:I) _=>sq_nonneg (p j-a j)) (Finset.mem_univ (0:I))
  unfold Q;rw [ha,sub_zero] at H;exact (sq_pos_of_pos hz).trans_le H

lemma qseg (p a:P) (i:I) (s:ℝ):Q (seg p i s) a=Q p a+2*(p i-a i)*s+s^2:=by
  have each (j:I):(seg p i s j-a j)^2=(p j-a j)^2+(if j=i then 2*(p i-a i)*s+s^2 else 0):=by
    by_cases h:j=i <;> simp [seg,del,h] <;> ring
  unfold Q;simp_rw [each,Finset.sum_add_distrib];simp;ring

lemma qD (p a:P) (i:I): HasDerivAt (fun s=>Q (seg p i s) a) (2*(p i-a i)) 0:=by
  simp_rw [qseg]
  have H:=(((hasDerivAt_id (0:ℝ)).const_mul (2*(p i-a i))).const_add (Q p a)).add (hasDerivAt_pow 2 0)
  convert H using 1 <;> first | rfl | simp

lemma pD (p:P) (i j:I):HasDerivAt (fun s=>seg p i s j) (del j i) 0:=by
  convert (((hasDerivAt_id (0:ℝ)).const_mul (del j i)).const_add (p j)) using 1 <;> first | rfl | simp

lemma kD {p a:P} (hz:0<p 0) (ha:a 0=0) (i:I):
    HasDerivAt (fun s=>K (seg p i s) a) (K p a*v p a i/p 0) 0:=by
  have hQ:Q p a≠0:=(qpos hz ha).ne'
  have H:=(pD p i 0).div (qD p a i) (by simpa using hQ)
  convert H using 1
  · rfl
  · simp only [seg0];unfold K v;rw [del_symm (0:I) i];field_simp [hz.ne',hQ] <;> ring

private def raw (p a:P) (i j:I):= -2*((del 0 i*(p j-a j)+p 0*del j i)/Q p a -
    (p 0*(p j-a j))*(2*(p i-a i))/(Q p a)^2)

lemma vD {p a:P} (hz:0<p 0) (ha:a 0=0) (i j:I):
    HasDerivAt (fun s=>v (seg p i s) a j) (raw p a i j) 0:=by
  have hQ:Q p a≠0:=(qpos hz ha).ne'
  have H:=(((pD p i 0).mul ((pD p i j).sub_const (a j))).div (qD p a i) (by simpa using hQ)).const_mul 2
  have S:=(hasDerivAt_const (0:ℝ) (del j 0)).sub H
  convert S using 1
  · funext s;simp only [v,Pi.sub_apply,Pi.div_apply,Pi.mul_apply];ring
  · simp only [Pi.mul_apply,seg0];unfold raw;field_simp [hQ];ring

theorem busemann_hess {p a:P} (hz:0<p 0) (ha:a 0=0) (i j:I):
    dcov (fun x k=>v x a k) p i j=v p a i*v p a j-del i j:=by
  have hQ:Q p a≠0:=(qpos hz ha).ne'
  unfold dcov dir;rw [(vD hz ha i j).deriv];unfold raw v;dsimp only;rw [ha,sub_zero,del_self]
  rw [←del_symm i 0,del_symm j i];field_simp [hz.ne',hQ];ring

lemma polar (p a b:P):
    (∑ i:I,(p i-a i)*(p i-b i))=(Q p a+Q p b-Q a b)/2:=by
  unfold Q;rw [←Finset.sum_add_distrib,←Finset.sum_sub_distrib,Finset.sum_div]
  exact Finset.sum_congr rfl (fun i _=>by ring)

theorem gradient_dot {p a b:P} (hz:0<p 0) (ha:a 0=0) (hb:b 0=0) :
    inner5 (v p a) (v p b)=1-2*Q a b*K p a*K p b:=by
  have A:Q p a≠0:=(qpos hz ha).ne'
  have B:Q p b≠0:=(qpos hz hb).ne'
  have e (i:I):v p a i*v p b i=
      (if i=0 then 1-2*p 0^2/Q p a-2*p 0^2/Q p b else 0)+
      (4*p 0^2/(Q p a*Q p b))*((p i-a i)*(p i-b i)):=by
    by_cases h:i=0 <;> simp [v,del,h,ha,hb] <;> field_simp [A,B] <;> ring
  unfold inner5;simp_rw [e,Finset.sum_add_distrib,←Finset.mul_sum];rw [polar]
  simp;unfold K;field_simp [A,B];ring

theorem gradient_unit {p a:P} (hz:0<p 0) (ha:a 0=0) : inner5 (v p a) (v p a)=1:=by
  rw [gradient_dot hz ha ha];simp [Q]

end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.busemann_hess
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.gradient_dot
