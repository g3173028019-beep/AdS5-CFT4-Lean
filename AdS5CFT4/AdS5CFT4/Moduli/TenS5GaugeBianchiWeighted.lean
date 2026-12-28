import AdS5CFT4.Gauge.KKNonAbelianCartesian
noncomputable section
namespace AdS5CFT4.Moduli.GaugeBianchiWeighted
open Matrix Finset Real AdS5CFT4.Gauge.KKNonAbelian
open scoped Matrix BigOperators
def anchor(T:Mat)(y:Vec):Vec:=(dot y (action T y))⁻¹•action T y
lemma actual_anchor(T:Mat)(y:Vec)(D:dot y (action T y)≠0):dot y (anchor T y)=1:=by
  unfold anchor
  change y⬝ᵥ((dot y (action T y))⁻¹•action T y)=1
  rw [dotProduct_smul,smul_eq_mul]
  change (dot y (action T y))⁻¹*dot y (action T y)=1
  exact inv_mul_cancel₀ D
def projectH(y h u:Vec):Vec:=u-dot y u•h
lemma projectH_tangent(y h u:Vec)(hh:dot y h=1):tangent y (projectH y h u):=by
  unfold tangent projectH
  change y⬝ᵥ(u-dot y u•h)=0
  rw [dotProduct_sub,dotProduct_smul,smul_eq_mul]
  change dot y u-dot y u*dot y h=0
  rw [hh,mul_one,sub_self]
lemma decompH(y h u:Vec):u=dot y u•h+projectH y h u:=by unfold projectH;abel
lemma generator_tan(y u v:Vec):tangent y (generator u v y):=by
  unfold tangent generator
  change y⬝ᵥ(dot y u•v-dot y v•u)=0
  rw [dotProduct_sub,dotProduct_smul,dotProduct_smul]
  change dot y u*dot y v-dot y v*dot y u=0
  ring
/-- Five other rows tangent: any anchor with y·h=1 gives the same
original orientation determinant. -/
lemma replace_anchor(y h u v r s t:Vec)(hy:unit y)(hh:dot y h=1)
 (hu:tangent y u)(hv:tangent y v)(hr:tangent y r)(hs:tangent y s)(ht:tangent y t):
 det6 ![h,u,v,r,s,t]=det6 ![y,u,v,r,s,t]:=by
  have H:tangent y (h-y):=by
    unfold tangent;change y⬝ᵥ(h-y)=0
    rw [dotProduct_sub];change dot y h-dot y y=0
    rw [hh,show dot y y=1 from hy,sub_self]
  have Z:det6 ![h-y,u,v,r,s,t]=0:=by
    apply actual_all_tangent_det_zero y _ hy
    intro i;fin_cases i
    · exact H
    · exact hu
    · exact hv
    · exact hr
    · exact hs
    · exact ht
  calc _=det6 ![y+(h-y),u,v,r,s,t]:=by rw [show y+(h-y)=h by abel]
       _=_:=by rw [det_first_add,Z,add_zero]
lemma remove_project_third(y h k r s a b:Vec):det6 ![h,k,projectH y h r,s,a,b]=det6 ![h,k,r,s,a,b]:=by
  have H:r=dot y r•h+projectH y h r:=decompH y h r
  conv_rhs=>rw [H]
  rw [det_third_add,det_third_smul,det_repeat02,mul_zero,zero_add]
lemma remove_project_fourth(y h k r s a b:Vec):det6 ![h,k,r,projectH y h s,a,b]=det6 ![h,k,r,s,a,b]:=by
  have H:s=dot y s•h+projectH y h s:=decompH y h s
  conv_rhs=>rw [H]
  rw [det_fourth_add,det_fourth_smul,det_repeat03,mul_zero,zero_add]
lemma remove_project_after(y h u v r a b:Vec):det6 ![u,v,h,projectH y h r,a,b]=det6 ![u,v,h,r,a,b]:=by
  have H:r=dot y r•h+projectH y h r:=decompH y h r
  conv_rhs=>rw [H]
  rw [det_fourth_add,det_fourth_smul,det_repeat23,mul_zero,zero_add]
/-- True general anchor Pfaffian split in ambient R6. -/
theorem actual_weighted_det_split(y h u v r s a b:Vec)(hy:unit y)(hh:dot y h=1)(ha:tangent y a)(hb:tangent y b):
 det6 ![u,v,r,s,a,b]=omega3 u v h (generator r s y) a b+omega3 r s h (generator u v y) a b:=by
  have H:det6 ![u,v,r,s,a,b]=dot y r*det6 ![u,v,h,s,a,b]+det6 ![u,v,projectH y h r,s,a,b]:=by
    conv_lhs=>rw [decompH y h r]
    rw [det_third_add,det_third_smul]
  have J:det6 ![u,v,projectH y h r,s,a,b]=dot y s*det6 ![u,v,projectH y h r,h,a,b]+det6 ![u,v,projectH y h r,projectH y h s,a,b]:=by
    conv_lhs=>rw [decompH y h s]
    rw [det_fourth_add,det_fourth_smul]
  have K:det6 ![u,v,projectH y h r,projectH y h s,a,b]=omega3 r s h (generator u v y) a b:=by
    rw [determinant_contraction y u v _ _ a b hy (projectH_tangent y h r hh) (projectH_tangent y h s hh) ha hb]
    unfold omega5 omega3
    rw [←replace_anchor y h _ _ _ _ _ hy hh (generator_tan y u v) (projectH_tangent y h r hh) (projectH_tangent y h s hh) ha hb,
        remove_project_third,remove_project_fourth,pair_swap]
  rw [H,J,K,swap23 u v h (projectH y h r) a b,remove_project_after]
  unfold omega3 generator
  rw [det_fourth_sub u v h (dot y r•s) (dot y s•r) a b,
      det_fourth_smul u v h s a b (dot y r),det_fourth_smul u v h r a b (dot y s)]
  ring
lemma weighted_omega_sum(B:Mat)(hb:skew B)(p:Pair)(y h a b:Vec):
 (∑q:Pair,pairWeight B q*pairOmega p h (pairGenerator q y) a b)=pairOmega p h (action B y) a b:=by
  have J:=congrArg (omega3Linear p h a b) (actual_pair_generator_resolution B hb y)
  simp only [map_sum,map_smul,smul_eq_mul] at J
  exact J
theorem actual_weighted_pfaffian(A B:Mat)(hA:skew A)(hB:skew B)(y h a b:Vec)
    (hy:unit y)(hh:dot y h=1)(ha:tangent y a)(hb:tangent y b):
    omegaF A h (action B y) a b+omegaF B h (action A y) a b=matPair (pfMatrix A B) a b:=by
  rw [←actual_pf_matrix_pair]
  unfold pfaffianMixed
  have E(p q:Pair):det6 ![cartAxis p.1,cartAxis p.2,cartAxis q.1,cartAxis q.2,a,b]=
      pairOmega p h (pairGenerator q y) a b+pairOmega q h (pairGenerator p y) a b:=
    actual_weighted_det_split y h _ _ _ _ a b hy hh ha hb
  simp_rw [E,mul_add,Finset.sum_add_distrib]
  have P:(∑p:Pair,∑q:Pair,pairWeight A p*pairWeight B q*pairOmega p h (pairGenerator q y) a b)=omegaF A h (action B y) a b:=by
    unfold omegaF;apply sum_congr rfl;intro p _
    calc _=pairWeight A p*(∑q:Pair,pairWeight B q*pairOmega p h (pairGenerator q y) a b):=by rw [mul_sum];apply sum_congr rfl;intro q _;ring
         _=_:=by rw [weighted_omega_sum B hB p]
  have Q:(∑p:Pair,∑q:Pair,pairWeight A p*pairWeight B q*pairOmega q h (pairGenerator p y) a b)=omegaF B h (action A y) a b:=by
    rw [sum_comm];unfold omegaF;apply sum_congr rfl;intro q _
    calc _=pairWeight B q*(∑p:Pair,pairWeight A p*pairOmega q h (pairGenerator p y) a b):=by rw [mul_sum];apply sum_congr rfl;intro p _;ring
         _=_:=by rw [weighted_omega_sum A hA q]
  rw [P,Q]
def magneticPairT(A B:Mat)(T:Mat)(y a b:Vec):ℝ:=omegaF A (anchor T y) (action B y) a b+omegaF B (anchor T y) (action A y) a b
def magnetic4T(L:ℝ)(T:Mat)(F:X→X→Mat)(μ ν ρ σ:X)(y a b:Vec):ℝ:=
    -L^4*(magneticPairT (F μ ν) (F ρ σ) T y a b-
      magneticPairT (F μ ρ) (F ν σ) T y a b+
      magneticPairT (F μ σ) (F ν ρ) T y a b)
theorem actual_magnetic_independent_T(L:ℝ)(T:Mat)(F:X→X→Mat)(hf:∀μ ν,skew (F μ ν))
    (μ ν ρ σ:X)(y a b:Vec)(D:dot y (action T y)≠0)(hy:unit y)(ha:tangent y a)(hb:tangent y b):
    magnetic4T L T F μ ν ρ σ y a b= -L^4*matPair (CS4 F μ ν ρ σ) a b:=by
  have E(A B:Mat)(hA:skew A)(hB:skew B):magneticPairT A B T y a b=matPair (pfMatrix A B) a b:=
    actual_weighted_pfaffian A B hA hB y (anchor T y) a b hy (actual_anchor T y D) ha hb
  unfold magnetic4T CS4
  rw [E _ _ (hf μ ν) (hf ρ σ),E _ _ (hf μ ρ) (hf ν σ),E _ _ (hf μ σ) (hf ν ρ),matPair_add,matPair_sub]
/-- True angular derivative of original scalar electric C∧Y DY. -/
def scalarElectric4(L:ℝ)(C:Mat)(a b:Vec):ℝ:=L*∑i:I,∑j:I,C i j*(a j*b i-b j*a i)
lemma actual_scalar_current(L:ℝ)(C:Mat)(a b:Vec):
    scalarElectric4 L C a b=L*matPair (Cᵀ-C) a b:=by
  have J:matPair Cᵀ a b=matPair C b a:=by
    unfold matPair dot action
    exact Matrix.dotProduct_transpose_mulVec C a b
  unfold scalarElectric4
  rw [matPair_sub,J,matPair_sum,matPair_sum]
  congr 1
  simp_rw [←sum_sub_distrib]
  apply sum_congr rfl;intro i _;apply sum_congr rfl;intro j _;ring
def YMrow(L:ℝ)(Z C:Mat)(F:X→X→Mat)(μ ν ρ σ:X):Mat:=
    Z+L•CS4 F μ ν ρ σ+(L^2)⁻¹•(C-Cᵀ)
def full4T(L:ℝ)(T Z C:Mat)(F:X→X→Mat)(μ ν ρ σ:X)(y a b:Vec):ℝ:=
    electric4 L Z a b+scalarElectric4 L C a b+magnetic4T L T F μ ν ρ σ y a b
/-- Z is the genuine covariant exterior derivative of inverse weighted
*F_B. C is original (T⁻¹*DT) four-form. Only final magnetic (2,3)
contributes to (4,2) by D²Y; exterior decomposition is physical input. -/
theorem actual_nonround_gauge_projection {L:ℝ}(lp:0<L)(T Z C:Mat)(hz:skew Z)
    (F:X→X→Mat)(hf:∀μ ν,skew (F μ ν))(μ ν ρ σ:X)(y a b:Vec)(D:dot y (action T y)≠0)
    (hy:unit y)(ha:tangent y a)(hb:tangent y b):
    full4T L T Z C F μ ν ρ σ y a b= -L^3*matPair (YMrow L Z C F μ ν ρ σ) a b:=by
  unfold full4T YMrow
  rw [actual_electric_four_projection L Z hz,actual_scalar_current,actual_magnetic_independent_T L T F hf μ ν ρ σ y a b D hy ha hb]
  simp only [matPair_add,matPair_sub,matPair_smul]
  field_simp [lp.ne'] <;>ring
theorem actual_full_YM_matter_iff {L:ℝ}(lp:0<L)(T Z C:Mat)(hz:skew Z)
    (F:X→X→Mat)(hf:∀μ ν,skew (F μ ν))(μ ν ρ σ:X)
    (D:∀y,unit y→dot y (action T y)≠0):
    (∀y a b:Vec,unit y→tangent y a→tangent y b→full4T L T Z C F μ ν ρ σ y a b=0)↔YMrow L Z C F μ ν ρ σ=0:=by
  rw [←all_angular_pairs_zero_iff]
  constructor
  · intro H y a b hy ha hb
    have J:=H y a b hy ha hb
    rw [actual_nonround_gauge_projection lp T Z C hz F hf μ ν ρ σ y a b (D y hy) hy ha hb] at J
    exact (mul_eq_zero.mp J).resolve_left (neg_ne_zero.mpr (pow_ne_zero _ lp.ne'))
  · intro H y a b hy ha hb
    rw [actual_nonround_gauge_projection lp T Z C hz F hf μ ν ρ σ y a b (D y hy) hy ha hb,H y a b hy ha hb,mul_zero]
theorem physical_YM_units {L:ℝ}(lp:0<L)(Z C:Mat)(F:X→X→Mat)(μ ν ρ σ:X):
    YMrow L Z C F μ ν ρ σ=0 ↔ L•Z= -(L^2)•CS4 F μ ν ρ σ-L⁻¹•(C-Cᵀ):=by
  have inv:L*(L^2)⁻¹=L⁻¹:=by field_simp [lp.ne'] <;>ring
  have E:L•YMrow L Z C F μ ν ρ σ=L•Z+(L^2)•CS4 F μ ν ρ σ+L⁻¹•(C-Cᵀ):=by
    unfold YMrow;rw [smul_add,smul_add,smul_smul,smul_smul,inv,pow_two]
  constructor
  · intro h;rw [h,smul_zero] at E
    calc L•Z=(L•Z+(L^2)•CS4 F μ ν ρ σ+L⁻¹•(C-Cᵀ))-(L^2)•CS4 F μ ν ρ σ-L⁻¹•(C-Cᵀ):=by abel
      _=_:=by rw [←E];simp
  · intro h
    have H:L•YMrow L Z C F μ ν ρ σ=0:=by rw [E,h,neg_smul];abel
    exact (smul_eq_zero.mp H).resolve_left lp.ne'
#print axioms actual_weighted_det_split
#print axioms actual_weighted_pfaffian
#print axioms actual_magnetic_independent_T
#print axioms actual_scalar_current
#print axioms actual_full_YM_matter_iff
#print axioms physical_YM_units
end AdS5CFT4.Moduli.GaugeBianchiWeighted
