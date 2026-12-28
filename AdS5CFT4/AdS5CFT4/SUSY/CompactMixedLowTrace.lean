import AdS5CFT4.SUSY.CompactMixedHamiltonian
import AdS5CFT4.SUSY.DerivativeFermionLowTrace
/-! Actual finite-color mixed trace Tr Z Ψ² and its two
annihilation packets in the full super-Bargmann module.
This goes beyond transporting a Ward eigenvalue from Tr Ψ³:
both F-term Hamiltonian channels are independently evaluated. -/
noncomputable section
open BigOperators Matrix
namespace AdS5CFT4.SUSY.CompactMixed
def X(N:ℕ):DerivativeFermion.Mat 1 N:=DerivativeFermion.X 1 N
def e{N:ℕ}(a b:Fin N):Occ N:=Finsupp.single (a,b) 1
def oneZ{N:ℕ}(a b:Fin N):F N→ₗ[ℂ]Mix N:=Finsupp.lsingle (e a b)
def noZ{N:ℕ}:F N→ₗ[ℂ]Mix N:=Finsupp.lsingle 0
def V(N:ℕ):Mix N:=∑a:Fin N,∑b:Fin N,oneZ a b ((X N^2) b a)
def TrZ(N:ℕ):Mix N:=∑a:Fin N,oneZ a a 1
def TrΨ(N:ℕ):F N:=Matrix.trace (X N)
lemma X_read(N:ℕ)(i j:Fin N):X N i j=DerivativeFermion.χ (mode (i,j)):=by
 exact DerivativeFermion.X_read (by decide) i j
lemma X_anti{N:ℕ}(i j a b:Fin N):X N i j*X N a b= -(X N a b*X N i j):=by
 exact DerivativeFermion.X_swap (by decide) i j a b
lemma BA_oneZ{N:ℕ}(p:Color N)(a b:Fin N)(u:F N):
 BA p (oneZ a b u)=if p=(a,b) then noZ u else 0:=by
 unfold oneZ noZ e
 simp only [Finsupp.lsingle_apply]
 rw [BA_single]
 by_cases H:p=(a,b)
 · subst p
   simp [dn]
 · simp [Finsupp.single_apply,Ne.symm H,H]
lemma FA_oneZ{N:ℕ}(p:Color N)(a b:Fin N)(u:F N):
 FA p (oneZ a b u)=oneZ a b (DerivativeFermion.A (mode p) u):=FA_single _ _ _
lemma FA_noZ{N:ℕ}(p:Color N)(u:F N):
 FA p (noZ u)=noZ (DerivativeFermion.A (mode p) u):=FA_single _ _ _
lemma FC_oneZ{N:ℕ}(p:Color N)(a b:Fin N)(u:F N):
 FC p (oneZ a b u)=oneZ a b (DerivativeFermion.χ (mode p)*u):=FC_single _ _ _
lemma FC_noZ{N:ℕ}(p:Color N)(u:F N):
 FC p (noZ u)=noZ (DerivativeFermion.χ (mode p)*u):=FC_single _ _ _
lemma BC_noZ{N:ℕ}(a b:Fin N)(u:F N):BC (a,b) (noZ u)=oneZ a b u:=by
 simp [noZ,oneZ,e,BC_single,up]
lemma noZ_sub{N:ℕ}(u v:F N):noZ (u-v)=noZ u-noZ v:=map_sub _ _ _
lemma noZ_smul{N:ℕ}(z:ℂ)(u:F N):noZ (z • u)=z • noZ u:=map_smul _ _ _
lemma oneZ_sub{N:ℕ}(a b:Fin N)(u v:F N):oneZ a b (u-v)=oneZ a b u-oneZ a b v:=map_sub _ _ _
lemma oneZ_smul{N:ℕ}(a b:Fin N)(z:ℂ)(u:F N):oneZ a b (z • u)=z • oneZ a b u:=map_smul _ _ _
lemma A_X{N:ℕ}(i j a b:Fin N):
 DerivativeFermion.A (mode (i,j)) (X N a b)=
   if i=a∧j=b then 1 else 0:=by
 rw [X_read,DerivativeFermion.A_letter]
 simp [DerivativeFermion.δ,mode,Prod.mk.injEq,ite_smul]
lemma A_square{N:ℕ}(i j a b:Fin N):
 DerivativeFermion.A (mode (i,j)) ((X N^2) a b)=
 (if i=a then X N j b else 0)-(if j=b then X N a i else 0):=by
 have E:=DerivativeFermion.AΦ_squareX (K:=1) (N:=N) (by decide) 1 i j a b
 simpa [DerivativeFermion.AΦ,DerivativeFermion.radialWeight,mode,X] using E
lemma A2_square{N:ℕ}(i j a b k:Fin N):
 DerivativeFermion.A (mode (k,j)) (DerivativeFermion.A (mode (i,k)) ((X N^2) b a))=
 (if i=b∧j=a then 1 else 0)-(if i=j∧k=a∧k=b then 1 else 0):=by
 rw [A_square,map_sub]
 have E:DerivativeFermion.A (mode (k,j)) (if i=b then X N k a else 0)=
    if i=b∧j=a then (1:F N) else 0:=by
  by_cases H:i=b <;>simp [H,A_X]
 have F:DerivativeFermion.A (mode (k,j)) (if k=a then X N b i else 0)=
    if i=j∧k=a∧k=b then (1:F N) else 0:=by
  by_cases H:k=a
  · simp only [H,if_true,A_X,true_and,and_true]
    by_cases E:j=i
    · subst j;simp
    · simp [E,Ne.symm E]
  · simp [H]
 rw [E,F]
lemma BA_V{N:ℕ}(i j:Fin N):BA (i,j) (V N)=noZ ((X N^2) j i):=by
 unfold V
 simp only [map_sum,BA_oneZ,Prod.mk.injEq,ite_and]
 simp [Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma Fminus_V_part{N:ℕ}(i j a b:Fin N):
 Fminus i j (oneZ a b ((X N^2) b a))=
    (if i=b∧j=a then (N:ℂ) • oneZ a b 1 else 0)-
    (if i=j∧a=b then oneZ a b 1 else 0):=by
 simp only [Fminus,LinearMap.sum_apply,Module.End.mul_apply,FA_oneZ,A2_square]
 have D(k:Fin N):oneZ a b ((if i=b∧j=a then (1:F N) else 0)-
    (if i=j∧k=a∧k=b then 1 else 0))=
    (if i=b∧j=a then oneZ a b 1 else 0)-(if i=j∧k=a∧k=b then oneZ a b 1 else 0):=by
  rw [map_sub]
  have L(c:Prop)[Decidable c]:(oneZ a b) (if c then (1:F N) else 0)=
     if c then oneZ a b 1 else 0:=by
    by_cases E:c
    · rw [if_pos E,if_pos E]
    · rw [if_neg E,if_neg E,map_zero]
  rw [L,L]
 simp only [D,Finset.sum_sub_distrib]
 have E:(∑k:Fin N,if i=b∧j=a then oneZ a b (1:F N) else 0)=
   if i=b∧j=a then (N:ℂ) • oneZ a b (1:F N) else 0:=by
  by_cases H:i=b∧j=a <;>simp [H,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ]
 have P:(∑k:Fin N,if i=j∧k=a∧k=b then oneZ a b (1:F N) else 0)=
   if i=j∧a=b then oneZ a b (1:F N) else 0:=by
  by_cases H:i=j
  · by_cases G:a=b
    · subst b;simp [H,Finset.sum_ite_eq']
    · have D(k:Fin N):¬(k=a∧k=b):=by intro ⟨u,v⟩;exact G (u.symm.trans v)
      simp [H,G,D]
  · simp [H]
 rw [E,P]
theorem Fminus_V{N:ℕ}(i j:Fin N):
 Fminus i j (V N)=(N:ℂ) • oneZ j i 1-(if i=j then TrZ N else 0):=by
 unfold V
 simp only [map_sum,Fminus_V_part,Finset.sum_sub_distrib]
 by_cases E:i=j
 · subst j
   simp [TrZ,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
 · simp [E,ite_and,Finset.sum_ite_eq,Finset.sum_ite_eq']
lemma Bminus_V_read{N:ℕ}(i j:Fin N):
 Bminus i j (V N)=(2:ℂ) • ((N:ℂ) • noZ (X N j i)-
   (if i=j then noZ (TrΨ N) else 0)):=by
 simp only [Bminus,LinearMap.sum_apply,LinearMap.sub_apply,Module.End.mul_apply]
 have E(k:Fin N):BA (k,j) (FA (i,k) (V N))=FA (i,k) (BA (k,j) (V N)):=by
  have A:=LinearMap.congr_fun (cross_BAFA (k,j) (i,k)) (V N)
  exact A
 simp only [E,BA_V,FA_noZ,A_square,map_sub]
 have J(k:Fin N):noZ ((if k=k then X N j i else 0)-(if j=i then X N k k else 0))-
   noZ ((if i=j then X N k k else 0)-(if k=k then X N j i else 0))=
   (2:ℂ) • (noZ (X N j i)-(if i=j then noZ (X N k k) else 0)):=by
  by_cases h:i=j
  · subst j;simp [map_sub];module
  · simp [h,Ne.symm h,map_sub];module
 -- Rewrite each row before performing the finite color sum.
 have L:(∑k:Fin N,(noZ (X N j i)-noZ (if j=i then X N k k else 0)-
   (noZ (if i=j then X N k k else 0)-noZ (X N j i))))=
   ∑k:Fin N,(2:ℂ) • (noZ (X N j i)-(if i=j then noZ (X N k k) else 0)):=by
  apply Finset.sum_congr rfl;intro k _
  simpa [map_sub] using J k
 simp only [ite_true] 
 rw [L,←Finset.smul_sum,Finset.sum_sub_distrib]
 have A:(∑k:Fin N,noZ (X N j i))=(N:ℂ) • noZ (X N j i):=by
  simp [Finset.sum_const,←Nat.cast_smul_eq_nsmul ℂ]
 have B:(∑k:Fin N,if i=j then noZ (X N k k) else 0)=(if i=j then noZ (TrΨ N) else 0):=by
  by_cases H:i=j <;>simp [H,TrΨ,Matrix.trace,Matrix.diag,map_sum]
 rw [A,B]
#print axioms Fminus_V
#print axioms Bminus_V_read
end AdS5CFT4.SUSY.CompactMixed
