import AdS5CFT4.Localization.SchurFlavorRootResidue
import AdS5CFT4.Localization.ClassicalRootMassRoots
/-! # Classical B/C/D root specialization of the one generic residue
Use the original previously checked positive root labels of
the B/C/D root action. Their actual integer characters on the
torus are the corresponding e_j±e_i and k e_i evaluations;
nonzero labels are proved once. The standard physical Weyl orders
for signed permutations supply the measure normalization.
-/
noncomputable section
open Filter Finset
open scoped Topology
namespace AdS5CFT4.Localization.SchurFlavor
open ClassicalRootMass SchurGas LatitudeCylinder
def rootWeight{N:ℕ}(k:ℕ):Root N→Fin N→ℤ
  | Sum.inl ((i,j),b)=>fun u↦(if u=j then 1 else 0)+(if u=i then (if b then 1 else -1) else 0)
  | Sum.inr i=>fun u↦if u=i then (k:ℤ) else 0
theorem actual_root_weight_nonzero{N k:ℕ}(e:Root N)(E:e∈roots N k):
    rootWeight k e≠0:=by
  classical
  have H:active k e:= (mem_filter.mp E).2
  cases e with
  | inl p=>
    rcases p with ⟨⟨i,j⟩,b⟩
    have I:i<j:=H
    intro Z
    have V:=congrFun Z j
    simp [rootWeight,I.ne'] at V
  | inr i=>
    have J:k≠0:=H
    intro Z
    have V:=congrFun Z i
    simp [rootWeight,J] at V
theorem actual_weight_read{N k:ℕ}(x:Fin N→ℝ)(e:Root N):
    (∑i:Fin N,(rootWeight k e i:ℝ)*x i)=rootVal k x e:=by
  classical
  cases e with
  | inl p=>
    rcases p with ⟨⟨i,j⟩,b⟩
    cases b <;> simp [rootWeight,rootVal,ite_mul,add_mul,sum_add_distrib] <;> ring
  | inr i=>simp [rootWeight,rootVal,ite_mul]
theorem torus_char_root_eq{N k:ℕ}(x:Fin N→ℝ)(e:Root N):
    torusChar (rootWeight k e) x=char 1 (rootVal k x e):=by
  unfold torusChar char
  rw [←Complex.exp_sum]
  congr 1
  push_cast [←actual_weight_read]
  simp only [Int.cast_one,one_mul]
  rw [show (2*(Real.pi:ℂ)*Complex.I)*(∑i:Fin N,(rootWeight k e i:ℂ)*(x i:ℂ))=
      ∑i:Fin N,(rootWeight k e i:ℂ)*(2*(Real.pi:ℂ)*Complex.I)*(x i:ℂ) by rw [mul_sum];apply sum_congr rfl;intro j _;ring]
def classicalWeylOrder(N k:ℕ):ℕ:=if k=0 then 2^(N-1)*N.factorial else 2^N*N.factorial
def classicalSchur(N k:ℕ)(q z:ℝ):ℝ:=genericIndex (roots N k) (rootWeight k) (classicalWeylOrder N k) q z
theorem classical_residue(N k:ℕ){q:ℝ}(Q:0<q)(Q1:q<1):
    Tendsto (fun z:ℝ↦(1-z)^N*classicalSchur N k q z) (𝓝[<] 1) (𝓝 ((classicalWeylOrder N k:ℝ)⁻¹)):=by
  exact generic_residue (roots N k) (rootWeight k) actual_root_weight_nonzero Q Q1 _
#print axioms actual_root_weight_nonzero
#print axioms torus_char_root_eq
#print axioms classical_residue
end AdS5CFT4.Localization.SchurFlavor
