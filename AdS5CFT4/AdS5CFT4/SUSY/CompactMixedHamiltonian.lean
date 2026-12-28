import AdS5CFT4.SUSY.CompactMixedAdjoint
/-! Source arXiv:2111.10149 Eq(2.20), restricted to one Z
and one Ψ, with original graded normal order and source
Beisert hep-th/0307015 Eq(2.16),(2.23) normalization.
The local density is 1−graded P (0 ZZ, ZΨ−ΨZ,
ΨZ−ZΨ, 2ΨΨ) in λ/(8π²) units, not the double-counted
periodic length-two density. Mixed F-term [Z,Ψ] and
fermion F-term 2Ψ² are literal color matrix packets.
Source one-loop formula input, not a fresh loop integral. -/
noncomputable section
open BigOperators
namespace AdS5CFT4.SUSY.CompactMixed
def Bminus{N:ℕ}(i j:Fin N):Op N:=
 ∑k:Fin N,(FA (k,j)*BA (i,k)-BA (k,j)*FA (i,k))
def Bplus{N:ℕ}(i j:Fin N):Op N:=
 ∑k:Fin N,(BC (i,k)*FC (k,j)-FC (i,k)*BC (k,j))
def Fminus{N:ℕ}(i j:Fin N):Op N:=∑k:Fin N,FA (k,j)*FA (i,k)
def Fplus{N:ℕ}(i j:Fin N):Op N:=∑k:Fin N,FC (i,k)*FC (k,j)
theorem mixed_F_adjoint{N:ℕ}(i j:Fin N):Adj (Bplus i j) (Bminus i j):=by
 unfold Bplus Bminus
 apply Adj_sum
 intro k _
 exact Adj_sub (Adj_mul (BC_adjoint (i,k)) (FC_adjoint (k,j)))
   (Adj_mul (FC_adjoint (i,k)) (BC_adjoint (k,j)))
theorem fermion_F_adjoint{N:ℕ}(i j:Fin N):Adj (Fplus i j) (Fminus i j):=by
 unfold Fplus Fminus
 apply Adj_sum
 intro k _
 exact Adj_mul (FC_adjoint (i,k)) (FC_adjoint (k,j))
def Hmixed(N:ℕ):Op N:=∑i:Fin N,∑j:Fin N,Bplus i j*Bminus i j
def Hfermion(N:ℕ):Op N:=∑i:Fin N,∑j:Fin N,Fplus i j*Fminus i j
/-- The scalar-scalar commutator vanishes for a single species,
and {Ψ,Ψ}=2Ψ², so coefficients are 1/N and 2/N. -/
def H(N:ℕ):Op N:=(1/(N:ℂ)) • (Hmixed N+(2:ℂ) • Hfermion N)
theorem actual_norm{N:ℕ}(v:Mix N):
 gram (H N v) v=(1/(N:ℂ))*(
  (∑i:Fin N,∑j:Fin N,gram (Bminus i j v) (Bminus i j v))+
  2*(∑i:Fin N,∑j:Fin N,gram (Fminus i j v) (Fminus i j v))):=by
 unfold H Hmixed Hfermion
 simp only [LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sum_apply,Module.End.mul_apply,
  gram_smul_left,gram_add_left,gram_sum_left]
 have E(i j:Fin N):gram (Bplus i j (Bminus i j v)) v=gram (Bminus i j v) (Bminus i j v):=
   mixed_F_adjoint i j (Bminus i j v) v
 have F(i j:Fin N):gram (Fplus i j (Fminus i j v)) v=gram (Fminus i j v) (Fminus i j v):=
   fermion_F_adjoint i j (Fminus i j v) v
 simp_rw [E,F]
 simp
theorem actual_nonnegative{N:ℕ}(v:Mix N):0≤(gram (H N v) v).re:=by
 rw [actual_norm]
 have E:(1/(N:ℂ))=↑(1/(N:ℝ)):=(Complex.ofReal_div 1 N).symm
 rw [E,Complex.mul_re]
 simp only [Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,Complex.add_re,Complex.re_sum]
 rw [Complex.mul_re]
 simp only [Complex.re_ofNat,Complex.im_ofNat,zero_mul,sub_zero,Complex.re_sum]
 apply mul_nonneg (by positivity)
 apply add_nonneg
 · exact Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>gram_nonneg _))
 · exact mul_nonneg (by norm_num) (Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>gram_nonneg _)))
/-- Exact kernel criterion for all polynomial states: every
original annihilation F-term must vanish. -/
theorem actual_kernel{N:ℕ}(hN:0<N)(v:Mix N):H N v=0↔
 (∀i j:Fin N,Bminus i j v=0)∧(∀i j:Fin N,Fminus i j v=0):=by
 constructor
 · intro h
   have F:=actual_norm v
   rw [h,gram_zero_left] at F
   have G:(∑i:Fin N,∑j:Fin N,gram (Bminus i j v) (Bminus i j v))+
     2*(∑i:Fin N,∑j:Fin N,gram (Fminus i j v) (Fminus i j v))=0:=by
    exact (mul_eq_zero.mp F.symm).resolve_left (by
      exact one_div_ne_zero (by exact_mod_cast hN.ne'))
   have R:=congrArg Complex.re G
   simp only [Complex.add_re,Complex.re_sum,Complex.mul_re,Complex.re_ofNat,Complex.im_ofNat,
    zero_mul,sub_zero,Complex.zero_re] at R
   have A:0≤∑i:Fin N,∑j:Fin N,(gram (Bminus i j v) (Bminus i j v)).re:=
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>gram_nonneg _))
   have B:0≤∑i:Fin N,∑j:Fin N,(gram (Fminus i j v) (Fminus i j v)).re:=
    Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>gram_nonneg _))
   constructor
   · intro i j
     by_contra E
     have P:=gram_positive _ E
     have L: (gram (Bminus i j v) (Bminus i j v)).re≤∑i:Fin N,∑j:Fin N,(gram (Bminus i j v) (Bminus i j v)).re:=
       (Finset.single_le_sum (fun k _=>gram_nonneg (Bminus i k v)) (Finset.mem_univ j)).trans
       (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>gram_nonneg (Bminus k l v))) (Finset.mem_univ i))
     linarith
   · intro i j
     by_contra E
     have P:=gram_positive _ E
     have L:(gram (Fminus i j v) (Fminus i j v)).re≤∑i:Fin N,∑j:Fin N,(gram (Fminus i j v) (Fminus i j v)).re:=
       (Finset.single_le_sum (fun k _=>gram_nonneg (Fminus i k v)) (Finset.mem_univ j)).trans
       (Finset.single_le_sum (fun k _=>Finset.sum_nonneg (fun l _=>gram_nonneg (Fminus k l v))) (Finset.mem_univ i))
     linarith
 · rintro ⟨A,B⟩
   simp [H,Hmixed,Hfermion,LinearMap.smul_apply,LinearMap.add_apply,LinearMap.sum_apply,Module.End.mul_apply,A,B]
#print axioms actual_norm
#print axioms actual_nonnegative
#print axioms actual_kernel
end AdS5CFT4.SUSY.CompactMixed
