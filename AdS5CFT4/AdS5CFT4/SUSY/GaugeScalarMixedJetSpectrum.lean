import AdS5CFT4.SUSY.GaugeScalarMixedJetTrace
/-! True finite-color physical four-state trace subspace
of the one-derivative mixed F⁺Z and gaugino sector.
Off-diagonal projected color metric separates the four
operators by actual annihilation. This rules out a
spurious eigenvalue from a dependent trace coordinate. -/
noncomputable section
namespace AdS5CFT4.SUSY.GaugeScalarMixed.JetTrace
open FullMixed BigOperators Matrix
open SL2Finite (Ix E)
open GaugeScalarMixed (metric metric_read)
lemma probe_metric{N:ℕ}(hN:0<N)(i j:Fin N)(H:i≠j):metric (i,j) (j,i)=1:=by
 rw [metric_read hN]
 simp [E,Matrix.trace_single_eq_of_ne _ _ _ H,Matrix.trace_single_eq_of_ne _ _ _ H.symm]
abbrev Mark:=Bool×Bool
def markState(N:ℕ)(u:Mark):Mix 4 4 N:=state N (false,u.1,u.2)
lemma canonicalLabelRead(a b:Mark):
 labelRead (tag (false,a.1,a.2)) (tag (false,b.1,b.2))=if a=b then 1 else 0:=by
 rcases a with ⟨s,t⟩;rcases b with ⟨u,v⟩
 cases s<;>cases t<;>cases u<;>cases v<;>norm_num [labelRead,ld,tag,siteLetter,koszul,odd]
lemma read_canonical{N:ℕ}(hN:0<N)(i j:Fin N)(H:i≠j)(a b:Mark):
 pairRemove (tag (false,a.1,a.2),(i,j),(j,i)) (markState N b)=
 if a=b then factor (false,b.1,b.2) • vacuum 4 4 N else 0:=by
 unfold markState state taggedTrace
 rw [map_smul,read_trace,canonicalLabelRead,probe_metric hN i j H]
 by_cases B:a=b <;>simp [B,smul_smul]
theorem canonical_independent{N:ℕ}(hN:2≤N)(c:Mark→ℂ)
 (E:∑a:Mark,c a • markState N a=0):c=0:=by
 let i:Fin N:=⟨0,by omega⟩
 let j:Fin N:=⟨1,by omega⟩
 have H:i≠j:=by intro E;have T:=congrArg Fin.val E;exact Nat.zero_ne_one T
 funext a
 have T:=congrArg (pairRemove (tag (false,a.1,a.2),(i,j),(j,i))) E
 simp only [map_sum,map_smul,map_zero,read_canonical (by omega:0<N) i j H,smul_ite,smul_zero,
  Finset.sum_ite_eq,Finset.mem_univ,ite_true,smul_smul] at T
 have U:(c a*factor (false,a.1,a.2))=0:=by
  by_contra J;exact (smul_ne_zero J (vacuum_nonzero 4 4 N)) T
 exact (mul_eq_zero.mp U).resolve_right (factor_ne _)
def Z0(N:ℕ):Mix 4 4 N:=A1 N+A2 N-B1 N-B2 N
def X1(N:ℕ):Mix 4 4 N:=A1 N-(3:ℂ) • A2 N
def X2(N:ℕ):Mix 4 4 N:=A1 N+(3:ℂ) • B1 N
def X3(N:ℕ):Mix 4 4 N:=A1 N+(3:ℂ) • B2 N
theorem four_eigen{N:ℕ}(hN:0<N):
 Hsu density (Z0 N)=0 ∧ Hsu density (X1 N)=(6:ℂ) • X1 N ∧
 Hsu density (X2 N)=(6:ℂ) • X2 N ∧ Hsu density (X3 N)=(6:ℂ) • X3 N:=by
 unfold Z0 X1 X2 X3
 simp only [map_add,map_sub,map_smul,physical_jet_A1 hN,physical_jet_A2 hN,physical_jet_B1 hN,physical_jet_B2 hN]
 constructor
 · module
 · constructor
   · module
   · constructor <;>module
theorem all_eigen_nonzero{N:ℕ}(hN:2≤N):
 Z0 N≠0 ∧ X1 N≠0 ∧ X2 N≠0 ∧ X3 N≠0:=by
 let z:Mark→ℂ:=fun a=>if a.1=a.2 then 1 else -1
 let f:Mark→ℂ:=fun a=>if a=(true,true) then 1 else if a=(false,false) then -3 else 0
 let g:Mark→ℂ:=fun a=>if a=(true,true) then 1 else if a=(false,true) then 3 else 0
 let k:Mark→ℂ:=fun a=>if a=(true,true) then 1 else if a=(true,false) then 3 else 0
 have Z:(∑a:Mark,z a • markState N a)=Z0 N:=by
  simp [z,markState,Z0,A1,A2,B1,B2,Fintype.sum_prod_type,Fintype.sum_bool] <;>module
 have F:(∑a:Mark,f a • markState N a)=X1 N:=by
  simp [f,markState,X1,A1,A2,Fintype.sum_prod_type,Fintype.sum_bool] <;>module
 have G:(∑a:Mark,g a • markState N a)=X2 N:=by
  simp [g,markState,X2,A1,B1,Fintype.sum_prod_type,Fintype.sum_bool] <;>module
 have K:(∑a:Mark,k a • markState N a)=X3 N:=by
  simp [k,markState,X3,A1,B2,Fintype.sum_prod_type,Fintype.sum_bool] <;>module
 refine ⟨?_,?_,?_,?_⟩
 · intro E;have C:=canonical_independent hN z (Z.trans E);have H:=congrArg (fun x:Mark→ℂ=>x (true,true)) C;simp [z] at H
 · intro E;have C:=canonical_independent hN f (F.trans E);have H:=congrArg (fun x:Mark→ℂ=>x (true,true)) C;simp [f] at H
 · intro E;have C:=canonical_independent hN g (G.trans E);have H:=congrArg (fun x:Mark→ℂ=>x (true,true)) C;simp [g] at H
 · intro E;have C:=canonical_independent hN k (K.trans E);have H:=congrArg (fun x:Mark→ℂ=>x (true,true)) C;simp [k] at H
def combination(N:ℕ)(a b c d:ℂ):Mix 4 4 N:=a • A1 N+b • A2 N+c • B1 N+d • B2 N
theorem actual_selected_square{N:ℕ}(hN:0<N)(a b c d:ℂ):
 Hsu density (Hsu density (combination N a b c d))=(6:ℂ) • Hsu density (combination N a b c d):=by
 unfold combination
 simp only [map_add,map_sub,map_neg,map_smul,physical_jet_A1 hN,physical_jet_A2 hN,
   physical_jet_B1 hN,physical_jet_B2 hN]
 module
theorem actual_selected_eigenvalue{N:ℕ}(hN:0<N)(a b c d l:ℂ)
 (W:combination N a b c d≠0)(E:Hsu density (combination N a b c d)=l • combination N a b c d):
 l=0∨l=6:=by
 have T:=actual_selected_square hN a b c d
 rw [E,map_smul,E,smul_smul,smul_smul] at T
 have H:(l*l-6*l) • combination N a b c d=0:=by rw [sub_smul,T,sub_self]
 have H0:l*l-6*l=0:=by
  by_contra K;exact (smul_ne_zero K W) H
 have F:l*(l-6)=0:=by rw [mul_sub,mul_comm l 6,H0]
 exact (mul_eq_zero.mp F).imp id (fun J=>sub_eq_zero.mp J)
theorem long_eigen_independent{N:ℕ}(hN:2≤N)(x y z:ℂ)
 (E:x • X1 N+y • X2 N+z • X3 N=0):x=0∧y=0∧z=0:=by
 let C:Mark→ℂ:=fun a=>if a=(true,true) then x+y+z else if a=(false,false) then -3*x else if a=(false,true) then 3*y else 3*z
 have T:(∑a:Mark,C a • markState N a)=x • X1 N+y • X2 N+z • X3 N:=by
  simp [C,markState,X1,X2,X3,A1,A2,B1,B2,Fintype.sum_prod_type,Fintype.sum_bool] <;>module
 have H:=canonical_independent hN C (T.trans E)
 have X:=congrArg (fun c:Mark→ℂ=>c (false,false)) H
 have Y:=congrArg (fun c:Mark→ℂ=>c (false,true)) H
 have Z:=congrArg (fun c:Mark→ℂ=>c (true,false)) H
 norm_num [C] at X Y Z
 exact ⟨X,Y,Z⟩
#print axioms actual_selected_eigenvalue
#print axioms long_eigen_independent
#print axioms canonical_independent
#print axioms four_eigen
#print axioms all_eigen_nonzero
end AdS5CFT4.SUSY.GaugeScalarMixed.JetTrace
