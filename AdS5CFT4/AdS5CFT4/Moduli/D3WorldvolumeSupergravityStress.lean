import AdS5CFT4.Moduli.D3WorldvolumeSupergravityHodge
noncomputable section
namespace AdS5CFT4.Moduli.D3WorldvolumeSugra
open Matrix Finset
open scoped BigOperators
def inverse(s:ℝ):I→ℝ | Sum.inl i=>s*sig i | Sum.inr _=>s⁻¹
def three(q:ℝ)(A:Field):I→I→I→ℝ
 | Sum.inl i,Sum.inl j,Sum.inr a=>q*A a i j
 | Sum.inl i,Sum.inr a,Sum.inl j=> -q*A a i j
 | Sum.inr a,Sum.inl i,Sum.inl j=>q*A a i j
 | _,_,_=>0
def contract(s q:ℝ)(A:Field)(i j:I):ℝ:=∑ p:I,∑ k:I,inverse s p*inverse s k*three q A i p k*three q A j p k
theorem actual_external {s:ℝ}(hs:s≠0)(q:ℝ)(A:Field)(i j:Fin 4):
    contract s q A (Sum.inl i) (Sum.inl j)=2*q^2*∑a:Fin 6,stress (A a) i j:=by
  have h1 (w x y:ℝ): s*w*s⁻¹*(q*x)*(q*y)=q^2*(w*x*y):=by field_simp [hs] <;>ring
  have h2 (w x y:ℝ): s⁻¹*(s*w)*(-q*x)*(-q*y)=q^2*(w*x*y):=by field_simp [hs] <;>ring
  simp only [contract,Fintype.sum_sum_type,inverse,three,mul_zero,zero_mul,sum_const_zero,add_zero,zero_add]
  simp_rw [h1,h2,←Finset.mul_sum]
  have comm : (∑k:Fin 4,∑a:Fin 6,sig k*A a i k*A a j k) = ∑a:Fin 6,∑k:Fin 4,sig k*A a i k*A a j k := Finset.sum_comm
  rw [comm]
  change q^2*(∑a:Fin 6,stress (A a) i j)+q^2*(∑a:Fin 6,stress (A a) i j)=_
  ring
theorem actual_internal (s q:ℝ)(A:Field)(a b:Fin 6):
    contract s q A (Sum.inr a) (Sum.inr b)=q^2*s^2*bil (A a) (A b):=by
  have h (u v x y:ℝ):(s*u)*(s*v)*(q*x)*(q*y)=q^2*s^2*(u*v*x*y):=by ring
  simp only [contract,Fintype.sum_sum_type,inverse,three,mul_zero,zero_mul,sum_const_zero,add_zero,zero_add]
  simp_rw [h,←Finset.mul_sum]
  rfl
theorem actual_mixed(s q:ℝ)(A:Field)(i:Fin 4)(a:Fin 6):contract s q A (Sum.inl i) (Sum.inr a)=0:=by simp [contract,Fintype.sum_sum_type,inverse,three]

def combined(s l q:ℝ)(E B:Fin 6→V)(i j:I):ℝ:=
    (l*contract s q (fun a=>F (E a) (B a)) i j+l⁻¹*contract s (-l*q) (fun a=>star (E a) (B a)) i j)/4
theorem actual_external_source {s l q:ℝ}(hs:s≠0)(hl:l≠0)(hq:q^2=1/2)(E B:Fin 6→V)(i j:Fin 4):
    combined s l q E B (Sum.inl i) (Sum.inl j)=l/2*∑a:Fin 6,maxwell (F (E a) (B a)) i j:=by
  have qr:(-l*q)^2=l^2/2:=by rw [show (-l*q)^2=l^2*q^2 by ring,hq];ring
  have hsum:(∑a:Fin 6,stress (star (E a) (B a)) i j)=2*(∑a:Fin 6,maxwell (F (E a) (B a)) i j)-(∑a:Fin 6,stress (F (E a) (B a)) i j):=by
    rw [Finset.mul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    rw [actual_dual_stress]
    unfold maxwell;ring
  unfold combined
  rw [actual_external hs,actual_external hs,hq,qr,hsum]
  field_simp [hl];ring
theorem actual_internal_cancel {l:ℝ}(hl:l≠0)(s q:ℝ)(E B:Fin 6→V)(a b:Fin 6):
    combined s l q E B (Sum.inr a) (Sum.inr b)=0:=by
  unfold combined
  rw [actual_internal,actual_internal,actual_dual_gram]
  field_simp [hl];ring
theorem actual_mixed_cancel(s l q:ℝ)(E B:Fin 6→V)(i:Fin 4)(a:Fin 6):combined s l q E B (Sum.inl i) (Sum.inr a)=0:=by simp [combined,actual_mixed]
def traceCombined(s l q:ℝ)(E B:Fin 6→V):ℝ:=∑ p:I,inverse s p*combined s l q E B p p
private theorem generic_maxwell_trace(A:M): (∑i:Fin 4,sig i*maxwell A i i)=0:=by
  simp [maxwell,stress,bil,eta,sig,Fin.sum_univ_succ] <;> ring

theorem actual_trace_cancel {s l q:ℝ}(hs:s≠0)(hl:l≠0)(hq:q^2=1/2)(E B:Fin 6→V):traceCombined s l q E B=0:=by
  unfold traceCombined
  rw [Fintype.sum_sum_type]
  simp only [actual_external_source hs hl hq,actual_internal_cancel hl,inverse,mul_zero,sum_const_zero,add_zero]
  have h (i:Fin 4)(a:Fin 6): (s*sig i)*(l/2*maxwell (F (E a) (B a)) i i)=s*(l/2)*(sig i*maxwell (F (E a) (B a)) i i):=by ring
  simp only [Finset.mul_sum]
  simp_rw [h,←Finset.mul_sum]
  have comm:(∑i:Fin 4,∑a:Fin 6,sig i*maxwell (F (E a) (B a)) i i)=∑a:Fin 6,∑i:Fin 4,sig i*maxwell (F (E a) (B a)) i i:=Finset.sum_comm
  have C:(∑i:Fin 4,sig i*∑a:Fin 6,maxwell (F (E a) (B a)) i i)=0:=by
    simp_rw [Finset.mul_sum]
    rw [comm]
    simp [generic_maxwell_trace]
  rw [C,mul_zero]
def eomSource(s l q:ℝ)(E B:Fin 6→V)(g:I→I→ℝ)(i j:I):ℝ:=combined s l q E B i j-traceCombined s l q E B*g i j/12
theorem actual_trace_reversed_source {s l q:ℝ}(hs:s≠0)(hl:l≠0)(hq:q^2=1/2)(E B:Fin 6→V)(g:I→I→ℝ)(i j:I):
    eomSource s l q E B g i j=combined s l q E B i j:=by simp [eomSource,actual_trace_cancel hs hl hq]
theorem actual_F5_bianchi_pair(E B:Fin 6→V)(a b:Fin 6):
    bil (star (E a) (B a)) (F (E b) (B b))-bil (star (E b) (B b)) (F (E a) (B a))=0:=by rw [actual_dual_wedge_sym];ring
#print axioms actual_external_source
#print axioms actual_internal_cancel
#print axioms actual_trace_reversed_source
#print axioms actual_F5_bianchi_pair
end AdS5CFT4.Moduli.D3WorldvolumeSugra
