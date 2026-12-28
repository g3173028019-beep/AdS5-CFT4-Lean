import AdS5CFT4.Gauge.STUHelicalBFReality
/-! Complexified *actual* physical pencil. No appeal to reality
of eigenvalues of an arbitrary nonsymmetric matrix. The precise
physical scale change and the real determinant correspondence
are proved, so every complex spectral root of the original
planar matrix is real and strictly above the AdS2 BF bound. -/
noncomputable section
namespace AdS5CFT4.Gauge.STUHelicalBF
open Matrix Complex AdS5CFT4.Moduli.STU AdS5CFT4.Gauge.STURCurrentIR
open scoped BigOperators

def originalTopZ(X E:Vec)(f:ZVec)(m k z:ℂ)(i:Fin 3):ℂ:=
  (m-k^2)*f i-(X i:ℂ)^2*k*∑j:Fin 3,(S E i j:ℂ)*f j+(E i:ℂ)*z
def originalBottomZ(X E:Vec)(f:ZVec)(m k z:ℂ):ℂ:=
  m*((E 0:ℂ)/(X 0:ℂ)^2*f 0+(E 1:ℂ)/(X 1:ℂ)^2*f 1+
      (E 2:ℂ)/(X 2:ℂ)^2*f 2)+(m-k^2)*z

theorem originalZ_top_binding(X E e:Vec)(x:ZVec)(R k:ℝ)(ell z:ℂ)
    (XR:X 0*X 1*X 2=1)(Rp:0<R)(bind:∀i,E i=X i*e i/R)(i:Fin 3):
    originalTopZ X E (fun j=>(X j:ℂ)*x j) (ell/(R:ℂ)^2) ((k:ℂ)/R) (z/R) i=
      (X i:ℂ)/(R:ℂ)^2*topZ e x ell k z i:=by
  have H: (X 0:ℂ)*(X 1:ℂ)*(X 2:ℂ)=1:=by exact_mod_cast XR
  have N:(R:ℂ)≠0:=ofReal_ne_zero.mpr Rp.ne'
  fin_cases i <;>
    norm_num [originalTopZ,topZ,Fin.sum_univ_three,S,bind,ofReal_mul,ofReal_div] <;>
    field_simp [N]
  · linear_combination -((X 0:ℂ)*(k:ℂ)*((e 2:ℂ)*x 1+(e 1:ℂ)*x 2))*H
  · linear_combination -((X 1:ℂ)*(k:ℂ)*((e 2:ℂ)*x 0+(e 0:ℂ)*x 2))*H
  · linear_combination -((X 2:ℂ)*(k:ℂ)*((e 1:ℂ)*x 0+(e 0:ℂ)*x 1))*H

theorem originalZ_bottom_binding(X E e:Vec)(x:ZVec)(R k:ℝ)(ell z:ℂ)
    (Xp:∀i,0<X i)(Rp:0<R)(bind:∀i,E i=X i*e i/R):
    originalBottomZ X E (fun j=>(X j:ℂ)*x j) (ell/(R:ℂ)^2) ((k:ℂ)/R) (z/R)=
      bottomZ e x ell k z/(R:ℂ)^3:=by
  unfold originalBottomZ bottomZ dotZ
  simp only [Fin.sum_univ_three,bind,ofReal_mul,ofReal_div]
  field_simp [ofReal_ne_zero.mpr Rp.ne',ofReal_ne_zero.mpr (Xp 0).ne',
    ofReal_ne_zero.mpr (Xp 1).ne',ofReal_ne_zero.mpr (Xp 2).ne'] <;>ring

theorem physical_mass_real {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h)
    (f:ZVec)(m z:ℂ)(k:ℝ)(T:∀i,originalTopZ (Xphys Q h) (Ephys Q h) f m k z i=0)
    (B:originalBottomZ (Xphys Q h) (Ephys Q h) f m k z=0)
    (N:f≠(fun _=>0)∨z≠0):m.im=0:=by
  let R:=radius Q h
  let X:=Xphys Q h
  let E:=Ephys Q h
  let e:=unitE Q h
  let x:ZVec:=fun i=>f i/(X i:ℂ)
  let ell:=m*(R:ℂ)^2
  let k0:=k*R
  let z0:=z*(R:ℂ)
  have Rp:0<R:=R_positive hp qp
  have Xp(i:Fin 3):0<X i:=X_positive hp qp i
  have Xn(i:Fin 3):(X i:ℂ)≠0:=ofReal_ne_zero.mpr (Xp i).ne'
  have Rn:(R:ℂ)≠0:=ofReal_ne_zero.mpr Rp.ne'
  have Fa:(fun i=>(X i:ℂ)*x i)=f:=by funext i;unfold x;field_simp [Xn i]
  have M:ell/(R:ℂ)^2=m:=by unfold ell;field_simp [Rn]
  have K:(k0:ℂ)/R=k:=by unfold k0;push_cast;field_simp [Rn]
  have Z:z0/R=z:=by unfold z0;field_simp [Rn]
  have T0(i:Fin 3):topZ e x ell k0 z0 i=0:=by
    have A:=originalZ_top_binding X E e x R k0 ell z0 (X_product hp qp) Rp (E_binding hp qp) i
    rw [Fa,M,K,Z,T i] at A
    exact (mul_eq_zero.mp A.symm).resolve_left (div_ne_zero (Xn i) (pow_ne_zero _ Rn))
  have B0:bottomZ e x ell k0 z0=0:=by
    have A:=originalZ_bottom_binding X E e x R k0 ell z0 Xp Rp (E_binding hp qp)
    rw [Fa,M,K,Z,B] at A
    exact (div_eq_zero_iff.mp A.symm).resolve_right (pow_ne_zero _ Rn)
  have NZ:x≠(fun _=>0)∨z0≠0:=by
    rcases N with H|H
    · left;intro J;apply H;rw [←Fa,J];funext i;simp
    · right;exact mul_ne_zero H Rn
  have W:=canonical_mass_real e x ell z0 k0 (electric_constraints hp qp ext).1 T0 B0 NZ
  change (m*(R:ℂ)^2).im=0 at W
  norm_num [pow_two,mul_im,mul_re] at W
  exact W.resolve_right Rp.ne'

def originalPencilZ(X E:Vec)(m:ℂ)(k:ℝ):Matrix (Fin 4) (Fin 4) ℂ:=
  !![m-(k:ℂ)^2,-(E 2:ℂ)*(X 0:ℂ)^2*k,-(E 1:ℂ)*(X 0:ℂ)^2*k,E 0;
     -(E 2:ℂ)*(X 1:ℂ)^2*k,m-(k:ℂ)^2,-(E 0:ℂ)*(X 1:ℂ)^2*k,E 1;
     -(E 1:ℂ)*(X 2:ℂ)^2*k,-(E 0:ℂ)*(X 2:ℂ)^2*k,m-(k:ℂ)^2,E 2;
     m*E 0/(X 0:ℂ)^2,m*E 1/(X 1:ℂ)^2,m*E 2/(X 2:ℂ)^2,m-(k:ℂ)^2]

def splitZ(v:Fin 4→ℂ):ZVec:=fun i=>v i.castSucc

theorem literalZ_rows(X E:Vec)(v:Fin 4→ℂ)(m:ℂ)(k:ℝ):
    (∀i:Fin 3,((originalPencilZ X E m k)*ᵥv) i.castSucc=
       originalTopZ X E (splitZ v) m k (v 3) i)∧
     ((originalPencilZ X E m k)*ᵥv) 3=originalBottomZ X E (splitZ v) m k (v 3):=by
  constructor
  · intro i
    fin_cases i <;>norm_num [originalPencilZ,originalTopZ,splitZ,S,mulVec,dotProduct,Fin.sum_univ_four,Fin.sum_univ_three] <;>ring
  · norm_num [originalPencilZ,originalBottomZ,splitZ,mulVec,dotProduct,Fin.sum_univ_four] <;>ring

theorem actual_root_real {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h)
    (m:ℂ)(k:ℝ)(D0:(originalPencilZ (Xphys Q h) (Ephys Q h) m k).det=0):
    m.im=0:=by
  obtain ⟨v,V,H⟩:=Matrix.exists_mulVec_eq_zero_iff.mpr D0
  have R:=literalZ_rows (Xphys Q h) (Ephys Q h) v m k
  have T(i:Fin 3):originalTopZ (Xphys Q h) (Ephys Q h) (splitZ v) m k (v 3) i=0:=by
    rw [←R.1 i,H];rfl
  have B:originalBottomZ (Xphys Q h) (Ephys Q h) (splitZ v) m k (v 3)=0:=by
    rw [←R.2,H];rfl
  apply physical_mass_real hp qp ext (splitZ v) m (v 3) k T B
  by_contra! N
  apply V
  funext i
  fin_cases i
  · exact congrFun N.1 (0:Fin 3)
  · exact congrFun N.1 (1:Fin 3)
  · exact congrFun N.1 (2:Fin 3)
  · exact N.2

theorem real_lift(X E:Vec)(m k:ℝ):
    originalPencilZ X E m k=(originalPencil X E m k).map ((Complex.ofRealHom):ℝ→+*ℂ):=by
  ext i j
  fin_cases i <;>fin_cases j <;> norm_num [originalPencilZ,originalPencil,Matrix.map_apply] <;>push_cast <;>ring

theorem physical_all_roots_above_BF {Q:Charge}{h:ℝ}(hp:0<h)(qp:∀i,0≤Q i)(ext:extremal Q h)
    (m:ℂ)(k:ℝ)(D0:(originalPencilZ (Xphys Q h) (Ephys Q h) m k).det=0):
    m.im=0∧ -1/(4*radius2 Q h)<m.re:=by
  have R:=actual_root_real hp qp ext m k D0
  refine ⟨R,?_⟩
  by_contra! BF
  have E:((m.re:ℝ):ℂ)=m:=by apply Complex.ext <;>simp [R]
  have L:=real_lift (Xphys Q h) (Ephys Q h) m.re k
  rw [←E,L] at D0
  have HD:=RingHom.map_det Complex.ofRealHom (originalPencil (Xphys Q h) (Ephys Q h) m.re k)
  have D1:Complex.ofRealHom ((originalPencil (Xphys Q h) (Ephys Q h) m.re k).det)=0:=HD.trans D0
  have D:(originalPencil (Xphys Q h) (Ephys Q h) m.re k).det=0:=by
    exact congrArg Complex.re D1
  exact original_determinant_no_BF hp qp ext m.re k BF D

#print axioms originalZ_top_binding
#print axioms actual_root_real
#print axioms physical_all_roots_above_BF
end AdS5CFT4.Gauge.STUHelicalBF
