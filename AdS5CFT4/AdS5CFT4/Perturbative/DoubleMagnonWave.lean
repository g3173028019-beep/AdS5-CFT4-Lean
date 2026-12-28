import AdS5CFT4.Perturbative.DoubleMagnonJetRead
import AdS5CFT4.Perturbative.DoubleMagnonDensity

/-! # Independent second-order worldsheet equations of the two-magnon map

The body polynomials are now the actual jets of scalar observations.
Taking their difference proves the sphere wave equation using the same
two-pulse coefficient subsequently read from the induced metric. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantMagnon.Double
open Real
set_option linter.unusedSimpArgs false

def scalar (s v a b d T U : ℝ) :=(rt s v a b d T U).val
theorem read_deriv (F : ℝ→J) (G : Good F) (φ : ℝ→ℝ) (E : ∀u,(F u).val=φ u) (u : ℝ) :
    deriv φ u=(F u).d ∧ deriv (deriv φ) u=(F u).dd:=by
  have J : deriv φ=fun t=>(F t).d:=by rw [←funext E];exact funext (fun t=>(G t).1.deriv)
  refine ⟨congrFun J u,?_⟩;rw [J];exact (G u).2.deriv

theorem tval (s v a b d T U : ℝ) : (tjet s v a b d U T).val=scalar s v a b d T U:=
  congrArg J.val (rt_eval s v a b d T U)
theorem xval (s v a b d T U : ℝ) : (xjet2 s v a b d T U).val=scalar s v a b d T U:=
  (congrArg J.val (rx_eval s v a b d T U)).trans rfl

theorem derivatives {v : ℝ} (V : 0<v) (s a b d T U : ℝ) :
    deriv (fun t=>scalar s v a b d t U) T=(rt s v a b d T U).d ∧
    deriv (deriv (fun t=>scalar s v a b d t U)) T=(rt s v a b d T U).dd ∧
    deriv (scalar s v a b d T) U=(rx s v a b d T U).d ∧
    deriv (deriv (scalar s v a b d T)) U=(rx s v a b d T U).dd:=by
  have A:=read_deriv _ (tgood V s a b d U) (fun t=>scalar s v a b d t U) (fun t=>tval s v a b d t U) T
  have B:=read_deriv _ (xgood V s a b d T) (scalar s v a b d T) (xval s v a b d T) U
  rw [rt_eval] at A;rw [rx_eval] at B
  exact ⟨A.1,A.2,B.1,B.2⟩

theorem probe_eq (P Q R D t u tt uu W s : ℝ) (N Nt Nx Ntt Nxx : Vec) (D0 : D≠0)
    (E : ∀i,(Ntt i-Nxx i)*D^2-2*(Nt i*t-Nx i*u)*D-N i*(tt-uu)*D+2*N i*(t^2-u^2)= -(s^2*D^2-2*W)*N i) :
    (jquot ⟨proj P Q R N,proj P Q R Nt,proj P Q R Ntt⟩ ⟨D,t,tt⟩).dd-
    (jquot ⟨proj P Q R N,proj P Q R Nx,proj P Q R Nxx⟩ ⟨D,u,uu⟩).dd=
       -(s^2-2*W/D^2)*(proj P Q R N/D):=by
  simp only [jquot];field_simp [D0];unfold proj
  linear_combination P*E 0+Q*E 1+R*E 2

theorem scalar_wave {s v : ℝ} (V : 0<v) (S : s^2+v^2=1) (a b d T U : ℝ) :
    let y:=cosh U;let m:=sinh (v*T)
    deriv (deriv (fun t=>scalar s v a b d t U)) T-deriv (deriv (scalar s v a b d T)) U=
      -(s^2-2*stretch s v y m/D v y m^2)*scalar s v a b d T U:=by
  obtain ⟨_,TT,_,UU⟩:=derivatives V s a b d T U
  rw [TT,UU]
  exact probe_eq _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (denominator V U T).ne'
    (eom_poly S (cosh_sq_sub_sinh_sq U) (cosh_sq_sub_sinh_sq (v*T)))



end AdS5CFT4.Perturbative.GiantMagnon.Double
#print axioms AdS5CFT4.Perturbative.GiantMagnon.Double.scalar_wave
