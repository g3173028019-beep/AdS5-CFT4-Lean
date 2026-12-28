import AdS5CFT4.SUSY.SchurGiantPlaneRotation
/-! Exact 16-real-component giant projector seed space, using the
already checked actual four joint Spin(6) eigenvectors rather than
postulated charge multiplicities. At the plane projection, exactly
two of four AdS components survive in each spherical basis state. -/
noncomputable section
open Matrix BigOperators
open scoped Kronecker
namespace AdS5CFT4.SUSY.IIBSpin
open SpatialTwist
abbrev GiantCoeffs:=Bool→Bool→V4
def coeffForm(s t:Bool):V4→ₗ[ℂ]ℂ where
 toFun:=fun u=>coef u s t
 map_add':=by intro a b;unfold coef;simp [Pi.add_apply];ring
 map_smul':=by intro z a;unfold coef;simp [Pi.smul_apply,smul_eq_mul];ring
def giantCoeff(v:V16):GiantCoeffs:=fun s t j=>coef (fun i=>v (i,j)) s t
def giantExpand(f:GiantCoeffs):V16:=∑s:Bool,∑t:Bool,tens (basis s t) (f s t)
lemma expand_column(f:GiantCoeffs)(j:SchurKK.Spin):
 (fun i=>giantExpand f (i,j))=∑s:Bool,∑t:Bool,(f s t j) • basis s t:=by
 ext i
 simp [giantExpand,tens,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
theorem expand_coeff(f:GiantCoeffs)(s t:Bool)(j:SchurKK.Spin):
 giantCoeff (giantExpand f) s t j=f s t j:=by
 unfold giantCoeff
 rw [expand_column]
 change coeffForm s t _=_
 simp only [map_sum,map_smul,smul_eq_mul,coeffForm,LinearMap.coe_mk,AddHom.coe_mk,coefficient_test]
 cases s<;>cases t<;>simp [mul_ite]
theorem coeff_complete(v:V16):giantExpand (giantCoeff v)=v:=by
 ext ⟨i,j⟩
 have E:=congrFun (basis_complete (fun k=>v (k,j))) i
 simpa [giantExpand,giantCoeff,tens,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm] using E
theorem expand_inj:Function.Injective giantExpand:=by
 intro f g E
 ext s t j
 have H:=congrArg (fun v=>giantCoeff v s t j) E
 simpa [expand_coeff] using H
lemma kron_tensor(A B:M)(u v:V4):
 (A⊗ₖ B) *ᵥ tens u v=tens (A *ᵥ u) (B *ᵥ v):=by
 have E:sK A*aK B=A⊗ₖ B:=by rw [sK,aK,←Matrix.mul_kronecker_mul,mul_one,one_mul]
 rw [←E,←Matrix.mulVec_mulVec,aK_tensor,sK_tensor]
lemma tensor_smul_left_g(z:ℂ)(u v:V4):tens (z • u) v=tens u (z • v):=by
 ext p;simp [tens,Pi.smul_apply,smul_eq_mul];ring
def eigenSign(s t:Bool):ℂ:=eSign s*eSign t
def timeBlock(s t:Bool)(v:V4):V4:=(-Complex.I*eigenSign s t) • (gLower 0 *ᵥ v)
lemma plane_tensor(s t:Bool)(v:V4):
 giantConstantA *ᵥ tens (basis s t) v=tens (basis s t) (timeBlock s t v):=by
 rw [giantConstantA,kron_tensor,Matrix.neg_mulVec,weight_eigen,←neg_smul,tensor_smul_left_g]
 unfold timeBlock eigenSign
 rw [show weights s t 0=eSign s*eSign t from rfl,neg_mul]
theorem plane_expand(f:GiantCoeffs):
 giantConstantA *ᵥ giantExpand f=giantExpand (fun s t=>timeBlock s t (f s t)):=by
 unfold giantExpand
 simp_rw [Matrix.mulVec_sum,plane_tensor]
lemma time_upper(v:V4)(j:Fin 2):
 (gLower 0 *ᵥ v) (Sum.inl j)=Complex.I*v (Sum.inl j):=by
 fin_cases j<;>norm_num [gLower,η,ga,scaleA,SchurKK.Γ,SchurKK.radial,
  Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply]
lemma time_lower(v:V4)(j:Fin 2):
 (gLower 0 *ᵥ v) (Sum.inr j)= -Complex.I*v (Sum.inr j):=by
 fin_cases j<;>norm_num [gLower,η,ga,scaleA,SchurKK.Γ,SchurKK.radial,
  Matrix.mulVec,dotProduct,Fintype.sum_sum_type,Fin.sum_univ_two,Matrix.one_apply]
lemma timeBlock_upper(s t:Bool)(v:V4)(j:Fin 2):
 timeBlock s t v (Sum.inl j)=eigenSign s t*v (Sum.inl j):=by
 unfold timeBlock
 rw [Pi.smul_apply,smul_eq_mul,time_upper]
 ring_nf
 rw [pow_two,Complex.I_mul_I]
 ring
lemma timeBlock_lower(s t:Bool)(v:V4)(j:Fin 2):
 timeBlock s t v (Sum.inr j)= -(eigenSign s t)*v (Sum.inr j):=by
 unfold timeBlock
 rw [Pi.smul_apply,smul_eq_mul,time_lower]
 ring_nf
 rw [pow_two,Complex.I_mul_I]
 ring
def halfBlock(s t:Bool)(v:Fin 2→ℂ):V4:=if s=t then Sum.elim 0 v else Sum.elim v 0
lemma timeBlock_half(s t:Bool)(v:V4):
 timeBlock s t v= -v↔∃u:Fin 2→ℂ,v=halfBlock s t u:=by
 constructor
 · intro H
   by_cases E:s=t
   · refine ⟨fun i=>v (Sum.inr i),?_⟩
     ext j;rcases j with j|j
     · have Z:=congrFun H (Sum.inl j)
       rw [timeBlock_upper] at Z
       have Q:eigenSign s t=1:=by subst t;cases s<;>norm_num [eigenSign,eSign]
       rw [Q,one_mul,Pi.neg_apply] at Z
       simp [halfBlock,E]
       linear_combination Z/2
     · simp [halfBlock,E]
   · refine ⟨fun i=>v (Sum.inl i),?_⟩
     ext j;rcases j with j|j
     · simp [halfBlock,E]
     · have Z:=congrFun H (Sum.inr j)
       rw [timeBlock_lower] at Z
       have Q:eigenSign s t= -1:=by cases s<;>cases t<;>first | contradiction | norm_num [eigenSign,eSign]
       rw [Q,neg_neg,one_mul,Pi.neg_apply] at Z
       simp [halfBlock,E]
       linear_combination Z/2
 · rintro ⟨u,rfl⟩
   ext j;rcases j with j|j
   · rw [timeBlock_upper];cases s<;>cases t<;>simp [halfBlock,eigenSign,eSign]
   · rw [timeBlock_lower];cases s<;>cases t<;>simp [halfBlock,eigenSign,eSign]
abbrev GiantHalfData:=Bool→Bool→Fin 2→ℂ
def giantHalfSeed(u:GiantHalfData):V16:=giantExpand (fun s t=>halfBlock s t (u s t))
theorem halfSeed_giant_inj:Function.Injective giantHalfSeed:=by
 intro u v H
 have E:=expand_inj H
 ext s t i
 by_cases Q:s=t
 · have Z:=congrFun (congrFun (congrFun E s) t) (Sum.inr i)
   simpa [halfBlock,Q] using Z
 · have Z:=congrFun (congrFun (congrFun E s) t) (Sum.inl i)
   simpa [halfBlock,Q] using Z
theorem actual_giant_half(v:V16):
 giantConstantA *ᵥ v= -v↔∃u:GiantHalfData,v=giantHalfSeed u:=by
 constructor
 · intro H
   have E(s t:Bool):timeBlock s t (giantCoeff v s t)= -(giantCoeff v s t):=by
    have T:giantConstantA *ᵥ giantExpand (giantCoeff v)= -(giantExpand (giantCoeff v)):=by
     simpa [coeff_complete] using H
    rw [plane_expand] at T
    -- coefficient extraction is linear on actual columns
    ext j
    have Z:=congrArg (fun w=>giantCoeff w s t j) T
    rw [expand_coeff] at Z
    have N(w:V16):giantCoeff (-w) s t j= -(giantCoeff w s t j):=by
     unfold giantCoeff
     change coeffForm s t (-(fun i=>w (i,j)))=_
     exact (coeffForm s t).map_neg _
    rw [N,expand_coeff] at Z
    exact Z
   have HH(s t:Bool):∃u:Fin 2→ℂ,giantCoeff v s t=halfBlock s t u:=(timeBlock_half _ _ _).mp (E s t)
   classical
   choose u h using HH
   refine ⟨u,?_⟩
   rw [←coeff_complete v,giantHalfSeed]
   congr 1
   funext s t
   exact h s t
 · rintro ⟨u,rfl⟩
   unfold giantHalfSeed
   rw [plane_expand]
   have E(s t:Bool):timeBlock s t (halfBlock s t (u s t))= -(halfBlock s t (u s t)):=
    (timeBlock_half _ _ _).mpr ⟨u s t,rfl⟩
   simp_rw [E]
   unfold giantExpand
   ext p
   simp [tens,Finset.sum_apply,Pi.neg_apply,mul_neg,Finset.sum_neg_distrib] <;>abel
theorem giant_real_half_dim:Module.finrank ℝ GiantHalfData=16:=by
 repeat rw [Module.finrank_pi_fintype]
 norm_num [Complex.finrank_real_complex]
#print axioms expand_coeff
#print axioms actual_giant_half
#print axioms halfSeed_giant_inj
#print axioms giant_real_half_dim
end AdS5CFT4.SUSY.IIBSpin
