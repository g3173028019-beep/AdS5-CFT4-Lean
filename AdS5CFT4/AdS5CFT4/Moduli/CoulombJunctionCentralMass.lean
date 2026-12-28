import AdS5CFT4.Moduli.CoulombJunctionCentralGeometry
/-! The charge-ray Gram is positive semidefinite. For a genuine
nonparallel three-prong charge configuration it is positive definite,
and the generic central-charge upper singular value is exactly the
calibrated physical junction energy. -/
noncomputable section
namespace AdS5CFT4.Moduli.JunctionCentral
open Junction SUSY.IIBSpin TwoCharge StaticForce Finset Real
open scoped BigOperators

def cross(f:Fin 3→ℂ)(i j:Fin 3):ℝ:=(f i).re*(f j).im-(f i).im*(f j).re
def gramDet(f:Fin 3→ℂ)(ell:Fin 3→ℝ):ℝ:=m00 f ell*m11 f ell-(m01 f ell)^2

theorem gram_sum(f:Fin 3→ℂ)(ell:Fin 3→ℝ):
    gramDet f ell=ell 0*ell 1*cross f 0 1^2+
      ell 0*ell 2*cross f 0 2^2+ell 1*ell 2*cross f 1 2^2:=by
  simp [gramDet,m00,m01,m11,cross,Fin.sum_univ_three]
  ring

theorem gram_nonneg(f:Fin 3→ℂ)(ell:Fin 3→ℝ)(he:∀i,0≤ell i):0≤gramDet f ell:=by
  rw [gram_sum]
  have H0:=he 0
  have H1:=he 1
  have H2:=he 2
  positivity

theorem gram_strict(f:Fin 3→ℂ)(ell:Fin 3→ℝ)(he:∀i,0<ell i)
    (h:cross f 0 1≠0):0<gramDet f ell:=by
  rw [gram_sum]
  have A:=mul_pos (mul_pos (he 0) (he 1)) (sq_pos_of_ne_zero h)
  have B:0≤ell 0*ell 2*cross f 0 2^2:=mul_nonneg (mul_nonneg (he 0).le (he 2).le) (sq_nonneg _)
  have C:0≤ell 1*ell 2*cross f 1 2^2:=mul_nonneg (mul_nonneg (he 1).le (he 2).le) (sq_nonneg _)
  linarith

theorem norm_sum {I:Type*}[Fintype I](f:I→ℂ)(ell:I→ℝ)(j:Plane):
    (∑ i,ell i*‖j (f i)‖^2)=m00 f ell+m11 f ell:=by
  simp only [j.norm_map,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,m00,m11,←sum_add_distrib]
  apply sum_congr rfl;intro i _;ring

def electric(T:ℝ)(j:Plane)(f:Fin 3→ℂ)(ell:Fin 3→ℝ)(J:D3Transverse):RealSix:=
  moment T (fun i=>(f i).re) (rayEnds (fun i=>j (f i)) J ell)
def magnetic(T:ℝ)(j:Plane)(f:Fin 3→ℂ)(ell:Fin 3→ℝ)(J:D3Transverse):RealSix:=
  moment T (fun i=>(f i).im) (rayEnds (fun i=>j (f i)) J ell)

theorem rayGram(T:ℝ)(j:Plane)(f:Fin 3→ℂ)(ell:Fin 3→ℝ)(J:D3Transverse)
    (hf:∑ i,f i=0):
    let E:=electric T j f ell J
    let M:=magnetic T j f ell J
    massSum E M=T^2*((m00 f ell)^2+2*(m01 f ell)^2+(m11 f ell)^2) ∧
    D E M=T^4*(gramDet f ell)^2:=by
  obtain ⟨E,M⟩:=ray_central_vectors j f ell J T hf
  dsimp [electric,magnetic,massSum,D,gramDet]
  rw [E,M,plane_norm_sq,plane_norm_sq,plane_dot]
  constructor <;>ring

theorem ray_largest_central {T:ℝ}(Tp:0≤T)(j:Plane)(f:Fin 3→ℂ)(ell:Fin 3→ℝ)
    (J:D3Transverse)(hf:∑i,f i=0)(he:∀i,0≤ell i):
    sqrt (massSum (electric T j f ell J) (magnetic T j f ell J)+
      2*sqrt (D (electric T j f ell J) (magnetic T j f ell J)))=
       T*(∑ i,ell i*‖j (f i)‖^2):=by
  obtain ⟨S,G⟩:=rayGram T j f ell J hf
  have P:0≤gramDet f ell:=gram_nonneg f ell he
  rw [S,G,show T^4*(gramDet f ell)^2=(T^2*gramDet f ell)^2 by ring,
    sqrt_sq (mul_nonneg (sq_nonneg _) P),norm_sum f ell j]
  have F:0≤T*(m00 f ell+m11 f ell):=by
    exact mul_nonneg Tp (add_nonneg (sum_nonneg (fun i _=>mul_nonneg (he i) (sq_nonneg _)))
      (sum_nonneg (fun i _=>mul_nonneg (he i) (sq_nonneg _))))
  rw [←sqrt_sq F]
  congr 1
  unfold gramDet
  ring

theorem ray_nonparallel_charge {T:ℝ}(Tp:0<T)(j:Plane)(f:Fin 3→ℂ)(ell:Fin 3→ℝ)
    (J:D3Transverse)(hf:∑i,f i=0)(he:∀i,0<ell i)(hne:cross f 0 1≠0):
    0<D (electric T j f ell J) (magnetic T j f ell J):=by
  obtain ⟨_,G⟩:=rayGram T j f ell J hf
  rw [G]
  have P:=gram_strict f ell he hne
  positivity

#print axioms gram_sum
#print axioms ray_largest_central
#print axioms ray_nonparallel_charge
end AdS5CFT4.Moduli.JunctionCentral
