import AdS5CFT4.Moduli.CoulombFermionEuclidean
/-! Real rest-mass shell of one separated color root. A genuine
Clifford involution selects eight complex positive-frequency
chiral states; the independent unused spatial gamma swaps its two
eigenspaces. No spinor helicity count assigned by hand. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombFermion
open Gauge Matrix Complex Finset SUSY.IIBSpin SUSY.ClassicalSYM
open scoped BigOperators

def gTime:M32:=g10 (.inl 0)
def gSpace:M32:=g10 (.inl 1)
def restInternal(d:ScalarLabel→ℝ):M32:=lorentzSlash (tenCoeff 0 d)
def restMom(m:ℝ):Space→ℝ:=fun j=>if j=0 then m else 0
def restShell(m:ℝ)(d:ScalarLabel→ℝ):M32:=lorentzSlash (tenCoeff (restMom m) d)

theorem rest_time_square:gTime*gTime= -(1:M32):=by rw [gTime,g10_sq];simp [sig10]
theorem rest_space_square:gSpace*gSpace=1:=by rw [gSpace,g10_sq];simp [sig10]
theorem rest_time_space_anti:gSpace*gTime= -(gTime*gSpace):=g10_anti (by decide)

theorem rest_internal_square(d:ScalarLabel→ℝ):
    restInternal d*restInternal d=(massSq d:ℂ) • (1:M32):=by
  rw [restInternal,actual_W_fermion_mass_square,ScalarPhoton.dot_zero_left,zero_add]

theorem actual_time_label:labelEquiv (.inl 0)=.inl 0:=by decide

theorem actual_space_label:labelEquiv (.inl 1)=.inl 1:=by decide

theorem rest_internal_anti(d:ScalarLabel→ℝ)(i:I10)
    (h:∃μ:Space,labelEquiv i=.inl μ):
    g10 i*restInternal d= -(restInternal d*g10 i):=by
  obtain ⟨μ,H⟩:=h
  unfold restInternal lorentzSlash
  simp only [Finset.mul_sum,Finset.sum_mul,mul_smul_comm,smul_mul_assoc,←Finset.sum_neg_distrib]
  apply sum_congr rfl;intro j _
  by_cases e:i=j
  · subst j
    simp [tenCoeff,H]
  · rw [g10_anti e,smul_neg]

theorem rest_time_internal_anti(d:ScalarLabel→ℝ):
    gTime*restInternal d= -(restInternal d*gTime):=
  rest_internal_anti d _ ⟨0,actual_time_label⟩

theorem rest_space_internal_anti(d:ScalarLabel→ℝ):
    gSpace*restInternal d= -(restInternal d*gSpace):=
  rest_internal_anti d _ ⟨1,actual_space_label⟩

theorem literal_rest_shell(m:ℝ)(d:ScalarLabel→ℝ):
    restShell m d=(m:ℂ) • gTime+restInternal d:=by
  have H(i:I10):tenCoeff (restMom m) d i=
      (if i=.inl 0 then m else 0)+tenCoeff 0 d i:=by
    unfold tenCoeff restMom
    by_cases e:i=.inl 0
    · subst i;simp [actual_time_label]
    · have J:labelEquiv i≠.inl 0:=by
        intro E;apply e;apply labelEquiv.injective;rw [E,actual_time_label]
      cases h:labelEquiv i with
      | inl μ=>
        have mn:μ≠0:=by intro k;subst μ;exact J h
        simp [e,mn]
      | inr I=>simp [e]
  unfold restShell restInternal lorentzSlash gTime
  simp_rw [H,Complex.ofReal_add,add_smul]
  rw [sum_add_distrib]
  congr 1
  simp only [apply_ite Complex.ofReal,Complex.ofReal_zero,ite_smul,zero_smul,sum_ite_eq',mem_univ,if_true]

def restSelect(m:ℝ)(d:ScalarLabel→ℝ):M32:=((m⁻¹:ℝ):ℂ) • (gTime*restInternal d)
def restSwap:M32:=gTime*gSpace

theorem actual_rest_select_square(m:ℝ)(d:ScalarLabel→ℝ)(hp:0<m)(hm:m^2=massSq d):
    restSelect m d*restSelect m d=1:=by
  unfold restSelect
  have E:(gTime*restInternal d)*(gTime*restInternal d)=
      (massSq d:ℂ) • (1:M32):=by
    calc
      _=gTime*(restInternal d*gTime)*restInternal d:=by noncomm_ring
      _= -(gTime*gTime)*(restInternal d*restInternal d):=by
        rw [show restInternal d*gTime= -(gTime*restInternal d) from by rw [rest_time_internal_anti d];simp]
        noncomm_ring
      _=_:=by rw [rest_time_square,rest_internal_square];simp
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,E,smul_smul,←hm]
  have M:(m:ℂ)≠0:=by exact_mod_cast hp.ne'
  push_cast
  have C:(m:ℂ)⁻¹*(m:ℂ)⁻¹*(m:ℂ)^2=1:=by field_simp
  rw [C,one_smul]

theorem actual_rest_swap_square:restSwap*restSwap=1:=by
  unfold restSwap
  calc
    _=gTime*(gSpace*gTime)*gSpace:=by noncomm_ring
    _= -(gTime*gTime)*(gSpace*gSpace):=by rw [rest_time_space_anti];noncomm_ring
    _=_:=by rw [rest_time_square,rest_space_square];simp

theorem actual_rest_anticommute(m:ℝ)(d:ScalarLabel→ℝ):
    restSelect m d*restSwap= -(restSwap*restSelect m d):=by
  unfold restSelect restSwap
  rw [smul_mul_assoc,mul_smul_comm,←smul_neg]
  apply congrArg (fun A:M32=>((m⁻¹:ℝ):ℂ) • A)
  have H:restInternal d*gTime= -(gTime*restInternal d):=by rw [rest_time_internal_anti d];simp
  have S:restInternal d*gSpace= -(gSpace*restInternal d):=by rw [rest_space_internal_anti d];simp
  calc
    _=gTime*(restInternal d*gTime)*gSpace:=by noncomm_ring
    _= -(gTime*gTime)*(restInternal d*gSpace):=by rw [H];noncomm_ring
    _=(gTime*gTime)*(gSpace*restInternal d):=by rw [S];noncomm_ring
    _= -(gTime*(gSpace*gTime)*restInternal d):=by rw [rest_time_space_anti];noncomm_ring
    _=_:=by noncomm_ring

theorem actual_rest_equation(m:ℝ)(d:ScalarLabel→ℝ)(hm:0<m)(v:V32):
    restShell m d*ᵥv=0 ↔ restSelect m d*ᵥv=v:=by
  have M:(m:ℂ)≠0:=by exact_mod_cast hm.ne'
  have E:gTime*restShell m d=(m:ℂ) • (restSelect m d-1):=by
    rw [literal_rest_shell,mul_add,mul_smul_comm,rest_time_square,restSelect,smul_sub,smul_smul]
    push_cast
    rw [mul_inv_cancel₀ M,one_smul]
    module
  constructor
  · intro H
    have P:=congrArg (fun u:V32=>gTime*ᵥu) H
    rw [Matrix.mulVec_mulVec,E,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at P
    exact sub_eq_zero.mp ((smul_eq_zero.mp P).resolve_left M)
  · intro H
    have K:(gTime*restShell m d)*ᵥv=0:=by
      rw [E,Matrix.smul_mulVec,Matrix.sub_mulVec,Matrix.one_mulVec,H,sub_self,smul_zero]
    have P:=congrArg (fun u:V32=>gTime*ᵥu) K
    rw [Matrix.mulVec_mulVec,←mul_assoc,rest_time_square,neg_mul,one_mul,Matrix.neg_mulVec,Matrix.mulVec_zero,neg_eq_zero] at P
    exact P

#print axioms literal_rest_shell
#print axioms actual_rest_select_square
#print axioms actual_rest_anticommute
#print axioms actual_rest_equation
end AdS5CFT4.Moduli.CoulombFermion
