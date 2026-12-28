import AdS5CFT4.Moduli.D3WarpEinstein
import AdS5CFT4.Moduli.D3MulticenterHarmonic
/-! Static, brane-homogeneous, minimally coupled real test scalar
on the true full Cartesian multiple-centre D3 solution. The
actual ten-dimensional determinant and inverse have exactly
opposite transverse warp weights, giving flat six-dimensional
harmonic equation on the genuine regular source complement. -/
noncomputable section
namespace AdS5CFT4.Moduli.Multi.StaticScalar
open Real Matrix Filter Set Finset
open scoped Matrix Topology BigOperators

abbrev Ix:=Fin 4⊕Fin 6
abbrev Mat:=Matrix Ix Ix ℝ

def sign:Fin 4→ℝ:=fun i=>if i=0 then -1 else 1
def gDiag(h:ℝ):Ix→ℝ:=Sum.elim (fun i=>sign i/sqrt h) (fun _=>sqrt h)
def g(h:ℝ):Mat:=diagonal (gDiag h)
def gInv(h:ℝ):Mat:=diagonal (Sum.elim (fun i=>sign i*sqrt h) (fun _=>(sqrt h)⁻¹))

theorem g_actual_external {h:ℝ}(hp:0<h)(i j:Fin 4):
    g h (.inl i) (.inl j)=Warp.metric (log h/4) (Warp.Ix.p i) (Warp.Ix.p j):=by
  have W:exp (2*(log h/4))=sqrt h:=by
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [←exp_natCast_mul,sq_sqrt hp.le]
    norm_num
    rw [show (2:ℝ)*(2*(log h/4))=log h by ring,exp_log hp]
  have N:exp (-2*(log h/4))=(sqrt h)⁻¹:=by rw [show -2*(log h/4)= -(2*(log h/4)) by ring,exp_neg,W]
  by_cases e:i=j
  · subst j
    simp only [g,diagonal_apply_eq,gDiag,Sum.elim_inl,Warp.metric,Warp.ηm,ite_true,N]
    unfold sign Warp.η;ring
  · simp [g,gDiag,sign,Warp.metric,Warp.ηm,e]

theorem g_actual_transverse {h:ℝ}(hp:0<h)(i j:Fin 6):
    g h (.inr i) (.inr j)=Warp.metric (log h/4) (Warp.Ix.t i) (Warp.Ix.t j):=by
  have W:exp (2*(log h/4))=sqrt h:=by
    apply (sq_eq_sq₀ (exp_pos _).le (sqrt_nonneg _)).mp
    rw [←exp_natCast_mul,sq_sqrt hp.le]
    norm_num
    rw [show (2:ℝ)*(2*(log h/4))=log h by ring,exp_log hp]
  by_cases e:i=j
  · subst j;simp [g,gDiag,Warp.metric,Warp.kd,W]
  · simp [g,gDiag,Warp.metric,Warp.kd,e]

theorem g_cross_zero(h:ℝ)(i:Fin 4)(j:Fin 6):
    g h (.inl i) (.inr j)=0 ∧ g h (.inr j) (.inl i)=0:=by simp [g]

theorem true_inverse {h:ℝ}(hp:0<h):(g h)⁻¹=gInv h:=by
  apply Matrix.inv_eq_right_inv
  unfold g gInv
  rw [diagonal_mul_diagonal]
  ext i j
  by_cases e:i=j
  · subst j
    cases i with
    | inl k =>
      simp only [gDiag,diagonal_apply_eq,Pi.mul_apply,Sum.elim_inl,Matrix.one_apply_eq]
      have s:sign k*sign k=1:=by unfold sign;split <;>norm_num
      field_simp [(sqrt_pos.mpr hp).ne']
      simpa [pow_two] using s
    | inr k =>
      simp [gDiag, (sqrt_pos.mpr hp).ne']
  · simp [Matrix.diagonal_apply_ne _ e,Matrix.one_apply_ne e]

theorem true_det {h:ℝ}(hp:0<h):(g h).det= -h:=by
  unfold g gDiag
  rw [det_diagonal,Fintype.prod_sum_type]
  norm_num [Fin.prod_univ_succ,sign]
  calc _= -(sqrt h)^2:=by field_simp [(sqrt_pos.mpr hp).ne'] <;>ring
       _=_:=by rw [sq_sqrt hp.le]

def vol(h:ℝ):ℝ:=sqrt |(g h).det|

theorem true_density {h:ℝ}(hp:0<h):vol h=sqrt h:=by rw [vol,true_det hp,abs_neg,abs_of_pos hp]

/-- Literal transverse scalar flux built from original 10d
inverse, density and arbitrary transverse differential. -/
def flux(h:ℝ)(d:Fin 6→ℝ)(i:Fin 6):ℝ:=
    vol h*(∑j:Fin 6,(g h)⁻¹ (.inr i) (.inr j)*d j)

theorem true_flux {h:ℝ}(hp:0<h)(d:Fin 6→ℝ)(i:Fin 6):flux h d i=d i:=by
  unfold flux
  rw [true_density hp,true_inverse hp]
  unfold gInv
  simp only [diagonal_apply,Sum.inr.injEq,Sum.elim_inr,ite_mul,zero_mul]
  simp [(sqrt_pos.mpr hp).ne']

def regular {K:ℕ}(P:Fin K→D3Transverse):Set D3Transverse:=(range P)ᶜ
theorem regular_open {K:ℕ}(P:Fin K→D3Transverse):IsOpen (regular P):=
  (finite_range P).isClosed.isOpen_compl

def bulkFlux {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    (d:D3Transverse→Fin 6→ℝ)(y:D3Transverse)(i:Fin 6):ℝ:=flux (multiWarp h P Q y) (d y) i

def bulkKG {K:ℕ}(h:ℝ)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    (d:D3Transverse→Fin 6→ℝ)(y:D3Transverse):ℝ:=
    (∑i:Fin 6,deriv (fun t:ℝ=>bulkFlux h P Q d (y+t•transverseAxis i) i) 0)/
      vol (multiWarp h P Q y)

theorem actual_static_operator {K:ℕ}(kp:0<K)(h:ℝ)(hp:0≤h)(P:Fin K→D3Transverse)(Q:Fin K→ℝ)
    (qp:∀i,0<Q i)(d:D3Transverse→Fin 6→ℝ)(dd:D3Transverse→Fin 6→Fin 6→ℝ)
    {y:D3Transverse}(hy:y∈regular P)
    (jet:∀i j,HasDerivAt (fun t:ℝ=>d (y+t•transverseAxis j) i) (dd y i j) 0):
    bulkKG h P Q d y=(∑i,dd y i i)/sqrt (multiWarp h P Q y):=by
  have pos:0<multiWarp h P Q y:=multiWarp_positive kp hp P Q qp y hy
  have J(i:Fin 6):
      HasDerivAt (fun t:ℝ=>bulkFlux h P Q d (y+t•transverseAxis i) i) (dd y i i) 0:=by
    have C:Continuous (fun t:ℝ=>y+t•transverseAxis i):=by fun_prop
    have N:∀ᶠ t in 𝓝 (0:ℝ),y+t•transverseAxis i∈regular P:=
      C.continuousAt.preimage_mem_nhds ((regular_open P).mem_nhds (by simpa using hy))
    have E:∀ᶠ t in 𝓝 (0:ℝ),bulkFlux h P Q d (y+t•transverseAxis i) i=d (y+t•transverseAxis i) i:=by
      filter_upwards [N] with t ht
      exact true_flux (multiWarp_positive kp hp P Q qp _ ht) _ _
    exact (jet i i).congr_of_eventuallyEq E
  unfold bulkKG
  simp only [fun i=>(J i).deriv,true_density pos]

#print axioms g_actual_external
#print axioms g_actual_transverse
#print axioms true_inverse
#print axioms true_det
#print axioms true_flux
#print axioms actual_static_operator
end AdS5CFT4.Moduli.Multi.StaticScalar
