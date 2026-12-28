import AdS5CFT4.SUSY.DerivativeFermionDynamicAdjoint
/-! True finite-color Lie algebra action, summed over every
derivative mode in the exterior Fock algebra. The color mixing
never changes derivative weight, essential for radial adjoints. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.DerivativeFermion
def G {K N:ℕ}(a b:Fin N):Op K N:=
 ∑m:Fin K,∑j:Fin N,(C (m,a,j)*A (m,b,j)-C (m,j,b)*A (m,j,a))
lemma G_vac {K N:ℕ}(a b:Fin N):G (K:=K) a b (1:Fock K N)=0:=by
 simp [G,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply,A_vac]
lemma CA_left{K N:ℕ}(p q r:Mode K N)(w:Fock K N):
 (C p*A q) (χ r*w)=δ q r • (χ p*w)+χ r*((C p*A q) w):=by
 simp only [Module.End.mul_apply,C,LinearMap.mulLeft_apply,car_mul,mul_sub,mul_smul_comm]
 rw [←mul_assoc,letter_swap p r,neg_mul,mul_assoc,sub_neg_eq_add]
lemma G_left{K N:ℕ}(a b i j:Fin N)(m:Fin K)(w:Fock K N):
 G a b (χ (m,i,j)*w)=
  ((if b=i then χ (m,a,j) else 0)-(if a=j then χ (m,i,b) else 0))*w+
   χ (m,i,j)*G a b w:=by
 unfold G
 simp only [LinearMap.sum_apply,LinearMap.sub_apply,CA_left,Finset.sum_sub_distrib,
  Finset.sum_add_distrib,Finset.mul_sum,mul_sub,ite_mul,zero_mul]
 have H:(∑n:Fin K,∑k:Fin N,δ (n,b,k) (m,i,j) • (χ (n,a,k)*w))=
  if b=i then χ (m,a,j)*w else 0:=by
  by_cases E:b=i <;>simp [δ,Prod.mk.injEq,E,ite_smul,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
 have J:(∑n:Fin K,∑k:Fin N,δ (n,k,a) (m,i,j) • (χ (n,k,b)*w))=
  if a=j then χ (m,i,b)*w else 0:=by
  by_cases E:a=j <;>simp [δ,Prod.mk.injEq,E,ite_smul,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
 rw [H,J]
 by_cases E:b=i <;>by_cases F:a=j <;>simp [E,F,sub_mul] <;>abel
def commEntry{K N:ℕ}(a b:Fin N)(T:Mat K N)(i j:Fin N):Fock K N:=
 (if b=i then T a j else 0)-(if a=j then T i b else 0)
lemma G_Φ_left{K N:ℕ}(a b:Fin N)(n:ℕ)(i j:Fin N)(w:Fock K N):
 G a b (Φ K N n i j*w)=commEntry a b (Φ K N n) i j*w+Φ K N n i j*G a b w:=by
 cases n with
 | zero=>simp [Φ,commEntry]
 | succ n=>
   by_cases h:n<K
   · simp only [Φ,ψ_read h,commEntry]
     exact G_left a b i j ⟨n,h⟩ w
   · simp [Φ,ψ,h,commEntry]
lemma G_Φ{K N:ℕ}(a b:Fin N)(n:ℕ)(i j:Fin N):
 G a b (Φ K N n i j)=commEntry a b (Φ K N n) i j:=by
 simpa [G_vac] using G_Φ_left a b n i j (1:Fock K N)
theorem G_pair_left{K N:ℕ}(a b:Fin N)(m n:ℕ)(i j:Fin N)(w:Fock K N):
 G a b ((Φ K N m*Φ K N n) i j*w)=
 commEntry a b (Φ K N m*Φ K N n) i j*w+(Φ K N m*Φ K N n) i j*G a b w:=by
 simp only [Matrix.mul_apply,Finset.sum_mul,map_sum]
 have H(k:Fin N):
    G a b (Φ K N m i k*Φ K N n k j*w)=
    (commEntry a b (Φ K N m) i k*Φ K N n k j+
      Φ K N m i k*commEntry a b (Φ K N n) k j)*w+
      Φ K N m i k*Φ K N n k j*G a b w:=by
   rw [mul_assoc,G_Φ_left,G_Φ_left,mul_add,add_mul,←mul_assoc,←mul_assoc,←mul_assoc]
   abel
 simp_rw [H]
 simp only [commEntry,sub_mul,mul_sub,ite_mul,mul_ite,zero_mul,mul_zero,add_mul,
   Finset.sum_add_distrib,Finset.sum_sub_distrib]
 by_cases E:b=i <;>by_cases F:a=j <;>
  simp [E,F,Finset.sum_ite_eq,Finset.sum_ite_eq',Matrix.mul_apply,Finset.sum_mul] <;>abel
theorem G_dΦ_left{K N:ℕ}(a b:Fin N)(m:ℕ)(i j:Fin N)(w:Fock K N):
 G a b (dΦ K N m i j*w)=commEntry a b (dΦ K N m) i j*w+dΦ K N m i j*G a b w:=by
 unfold dΦ conv
 simp only [Matrix.smul_apply,Matrix.sum_apply,smul_mul_assoc,Finset.sum_mul,map_smul,map_sum,G_pair_left]
 simp only [commEntry,Finset.sum_add_distrib,Finset.sum_sub_distrib,smul_add,smul_sub,sub_mul]
 by_cases E:b=i <;>by_cases F:a=j <;>simp [E,F,Finset.sum_mul] <;>abel
lemma G_dgen{K N:ℕ}(a b:Fin N)(p:Mode K N):
 G a b (dgen p)=commEntry a b (dΦ K N (p.1.val+1)) p.2.1 p.2.2:=by
 simpa [dgen,G_vac] using G_dΦ_left a b (p.1.val+1) p.2.1 p.2.2 (1:Fock K N)
#print axioms G_left
#print axioms G_dΦ_left
end AdS5CFT4.SUSY.DerivativeFermion
