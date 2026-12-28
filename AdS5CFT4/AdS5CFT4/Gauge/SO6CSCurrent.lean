import AdS5CFT4.Gauge.SO6CSCurvature
/-! The non-Abelian Chern–Simons Euler current is the actual dual
matrix-valued four-form F∧F. Its divergence is a genuine covariant
Bianchi cancellation, with no commutativity assumption. A factor 1/4
converts the two antisymmetric curvature components into ordered
exterior coefficients. -/
noncomputable section
namespace AdS5CFT4.Gauge.SO6CS
open Matrix
open scoped BigOperators
theorem alt_sum {ι:Type*}[Fintype ι](f:ι→Perm→Mat):
    ∑i:ι,alt (f i)=alt (fun σ=>∑i:ι,f i σ):=by
  unfold alt
  rw [Finset.sum_comm]
  simp only [Finset.smul_sum]

theorem comm_alt (X:Mat)(f:Perm→Mat):comm X (alt f)=alt (fun σ=>comm X (f σ)):=by
  unfold comm alt
  simp only [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_smul,Matrix.smul_mul,
    smul_sub,Finset.sum_sub_distrib]
theorem comm_smul (a:ℂ)(X Y:Mat):comm X (a•Y)=a•comm X Y:=by
  simp [comm,Matrix.mul_smul,Matrix.smul_mul,smul_sub]

/-- Explicitly antisymmetrize the real curvature Bianchi row over the
three derivative/field indices; both possible matrix orders matter. -/
theorem Bianchi_alt_left (A:One)(P:Two)(Q:Three)
    (sym:∀i j k,Q i j k=Q j i k):
    alt (fun σ=>DF A P Q (σ 0) (σ 1) (σ 2)*F A P (σ 3) (σ 4))=0:=by
  let f:Perm→Mat:=fun σ=>DF A P Q (σ 0) (σ 1) (σ 2)*F A P (σ 3) (σ 4)
  let g:Perm→Mat:=fun σ=>DF A P Q (σ 1) (σ 2) (σ 0)*F A P (σ 3) (σ 4)
  let h:Perm→Mat:=fun σ=>DF A P Q (σ 2) (σ 0) (σ 1)*F A P (σ 3) (σ 4)
  obtain ⟨c0,c1,c2,c3,c4⟩:=cyc3_values
  have G:alt g=alt f:=by simpa only [f,g,Equiv.Perm.mul_apply,c0,c1,c2,c3,c4] using alt_cyc3 f
  have H:alt h=alt g:=by simpa only [g,h,Equiv.Perm.mul_apply,c0,c1,c2,c3,c4] using alt_cyc3 g
  have Z:alt f+alt g+alt h=0:=by
    rw [←alt_add,←alt_add]
    have E:(fun σ=>f σ+g σ+h σ)=(fun _:Perm=>(0:Mat)):=by
      funext σ
      dsimp only [f,g,h]
      rw [←add_mul,←add_mul,actual_Bianchi A P Q sym,zero_mul]
    rw [E,alt_zero]
  rw [H,G] at Z
  change alt f=0
  ext i j
  have E:=congrFun (congrFun Z i) j
  simp only [Matrix.add_apply,Matrix.zero_apply] at E
  simp only [Matrix.zero_apply]
  linear_combination (1/3:ℂ)*E

theorem Bianchi_alt_right (A:One)(P:Two)(Q:Three)
    (sym:∀i j k,Q i j k=Q j i k):
    alt (fun σ=>F A P (σ 3) (σ 4)*DF A P Q (σ 0) (σ 1) (σ 2))=0:=by
  let f:Perm→Mat:=fun σ=>F A P (σ 3) (σ 4)*DF A P Q (σ 0) (σ 1) (σ 2)
  let g:Perm→Mat:=fun σ=>F A P (σ 3) (σ 4)*DF A P Q (σ 1) (σ 2) (σ 0)
  let h:Perm→Mat:=fun σ=>F A P (σ 3) (σ 4)*DF A P Q (σ 2) (σ 0) (σ 1)
  obtain ⟨c0,c1,c2,c3,c4⟩:=cyc3_values
  have G:alt g=alt f:=by simpa only [f,g,Equiv.Perm.mul_apply,c0,c1,c2,c3,c4] using alt_cyc3 f
  have H:alt h=alt g:=by simpa only [g,h,Equiv.Perm.mul_apply,c0,c1,c2,c3,c4] using alt_cyc3 g
  have Z:alt f+alt g+alt h=0:=by
    rw [←alt_add,←alt_add]
    have E:(fun σ=>f σ+g σ+h σ)=(fun _:Perm=>(0:Mat)):=by
      funext σ
      dsimp only [f,g,h]
      rw [←mul_add,←mul_add,actual_Bianchi A P Q sym,mul_zero]
    rw [E,alt_zero]
  rw [H,G] at Z
  change alt f=0
  ext i j
  have E:=congrFun (congrFun Z i) j
  simp only [Matrix.add_apply,Matrix.zero_apply] at E
  simp only [Matrix.zero_apply]
  linear_combination (1/3:ℂ)*E

def exchangePairs:Perm:=Equiv.swap 1 3*Equiv.swap 2 4
theorem exchange_values:exchangePairs 0=0∧exchangePairs 1=3∧exchangePairs 2=4∧
    exchangePairs 3=1∧exchangePairs 4=2:=by decide
theorem exchange_sign:eps exchangePairs=1:=by norm_num [exchangePairs,eps,Equiv.Perm.sign_mul,Equiv.Perm.sign_swap]

def current(A:One)(P:Two)(i:Ix):Mat:=
  (1/4:ℂ)•alt (fun σ=>if σ 0=i then F A P (σ 1) (σ 2)*F A P (σ 3) (σ 4) else 0)
def currentJet(A:One)(P:Two)(Q:Three)(a i:Ix):Mat:=
  (1/4:ℂ)•alt (fun σ=>if σ 0=i then
    dF A P Q a (σ 1) (σ 2)*F A P (σ 3) (σ 4)+F A P (σ 1) (σ 2)*dF A P Q a (σ 3) (σ 4) else 0)

theorem cov_current(A:One)(P:Two)(Q:Three)(a i:Ix):
    currentJet A P Q a i+comm (A a) (current A P i)=
    (1/4:ℂ)•alt (fun σ=>if σ 0=i then
    DF A P Q a (σ 1) (σ 2)*F A P (σ 3) (σ 4)+F A P (σ 1) (σ 2)*DF A P Q a (σ 3) (σ 4) else 0):=by
  unfold currentJet current
  rw [comm_smul,comm_alt,←smul_add,←alt_add]
  congr 2
  funext σ
  by_cases h:σ 0=i
  · simp only [if_pos h,DF,comm];noncomm_ring
  · simp [h,comm]

theorem actual_cov_divergence(A:One)(P:Two)(Q:Three)
    (sym:∀i j k,Q i j k=Q j i k):
    ∑i:Ix,(currentJet A P Q i i+comm (A i) (current A P i))=0:=by
  simp_rw [cov_current]
  rw [←Finset.smul_sum,alt_sum]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  rw [alt_add,Bianchi_alt_left A P Q sym]
  let f:Perm→Mat:=fun σ=>F A P (σ 3) (σ 4)*DF A P Q (σ 0) (σ 1) (σ 2)
  obtain ⟨b0,b1,b2,b3,b4⟩:=exchange_values
  have R:=alt_reindex f exchangePairs
  rw [exchange_sign,one_smul] at R
  have R':alt (fun σ=>F A P (σ 1) (σ 2)*DF A P Q (σ 0) (σ 3) (σ 4))=alt f:=by
    simpa only [f,Equiv.Perm.mul_apply,b0,b1,b2,b3,b4] using R
  rw [R',show alt f=0 from Bianchi_alt_right A P Q sym,zero_add,smul_zero]
#print axioms Bianchi_alt_left
#print axioms actual_cov_divergence
end AdS5CFT4.Gauge.SO6CS
