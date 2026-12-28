import AdS5CFT4.Moduli.D3UniformShellPoissonModes
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Existence of a positive Dirichlet reference zero by a direct
radial-flux comparison. If the regular solution stayed positive
forever, x u' would decrease and must become negative beyond the
centrifugal barrier; integrating its negative upper bound /x then
forces a sign change. Rolle gives a positive Neumann zero. This is
only existence of candidate nonzero branches, not root ordering,
completeness or all spectra. -/
noncomputable section
namespace AdS5CFT4.Moduli.UniformShell
open Set Filter Real
open scoped Topology

def refFlux (ell:ℕ) (x:ℝ) : ℝ := x*refD ell 1 x

theorem refFlux_jet (ell:ℕ) {x:ℝ} (xp:0<x) :
    HasDerivAt (refFlux ell) ((((ell:ℝ)+2)^2/x-x)*refU ell 1 x) x := by
  apply ((hasDerivAt_id x).mul (refU_second ell 1 x)).congr_deriv
  have E:=actual_ref_bessel ell 1 x
  unfold besselOp at E
  simp only [id_eq]
  field_simp [xp.ne']
  linear_combination E

theorem ref_positive_near_zero (ell:ℕ) :
    ∀ᶠ x : ℝ in 𝓝[>] 0,0<refU ell 1 x := by
  have H := (((pWave_cont (ell+2) 1).continuousAt (x:=0)).eventually_const_lt
    (pWave_zero (ell+2) 1)).filter_mono (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)))
  filter_upwards [self_mem_nhdsWithin,H] with x (hx:0<x) hp
  exact mul_pos (pow_pos hx _) hp

theorem ref_positive_of_nozero (ell:ℕ)
    (hn : ∀ x:ℝ,0<x → refU ell 1 x≠0) (x:ℝ) (xp:0<x) :
    0<refU ell 1 x := by
  by_contra hh
  have I : ∀ᶠ y:ℝ in 𝓝[>] 0,y∈Ioo 0 x := Ioo_mem_nhdsGT xp
  obtain ⟨y,hy,hpy⟩ := (I.and (ref_positive_near_zero ell)).exists
  have C := (refU_cont ell 1).continuousOn (s:=Icc y x)
  have R : (0:ℝ)∈Icc (refU ell 1 x) (refU ell 1 y) := ⟨le_of_not_gt hh,hpy.le⟩
  obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' hy.2.le C R
  exact hn z (hy.1.trans_le hz.1) hz0

theorem ref_flux_negative (ell:ℕ) {A:ℝ} (Ap:0<A)
    (fp : ∀x:ℝ,0<x → 0<refU ell 1 x)
    (barrier : ∀x:ℝ,A≤x → ((ell:ℝ)+2)^2/x-x≤ -1) :
    ∃ B : ℝ,A≤B ∧ refFlux ell B<0 := by
  by_contra h
  let f := refU ell 1
  let F := refFlux ell
  have Fn (x:ℝ)(hx:A≤x) : 0≤F x := le_of_not_gt (fun H ↦ h ⟨x,hx,H⟩)
  have fmono : MonotoneOn f (Ici A) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici A) (refU_cont ell 1).continuousOn
    · intro x _;exact (refU_jet ell 1 x).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(refU_jet ell 1 x).deriv]
      have E:=Fn x hx.le
      exact (mul_nonneg_iff_of_pos_left (Ap.trans hx)).mp E
  have gp (x:ℝ)(hx:A≤x) : f A≤f x := fmono (by simp) hx hx
  let G := fun x:ℝ ↦ F x+f A*x
  have Gjet (x:ℝ)(xp:0<x) : HasDerivAt G
      ((((ell:ℝ)+2)^2/x-x)*f x+f A) x := by
    have J:=(refFlux_jet ell xp).fun_add ((hasDerivAt_id x).const_mul (f A))
    simpa [G,F,f] using! J
  have Ganti : AntitoneOn G (Ici A) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici A)
    · intro x hx;exact (Gjet x (Ap.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (Gjet x (Ap.trans hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(Gjet x (Ap.trans hx)).deriv]
      have E := mul_le_mul_of_nonneg_right (barrier x hx.le) (fp x (Ap.trans hx)).le
      linarith [gp x hx.le]
  let B := A+F A/f A+1
  have AB : A≤B := by
    have N:=div_nonneg (Fn A le_rfl) (fp A Ap).le
    unfold B;linarith
  have Gle := Ganti (show A∈Ici A by simp) AB AB
  have N := Fn B AB
  have E : f A*B=f A*A+F A+f A := by
    unfold B
    have fn:f A≠0:=(fp A Ap).ne'
    field_simp [fn] <;>ring
  change F B+f A*B≤F A+f A*A at Gle
  rw [E] at Gle
  linarith [fp A Ap]

theorem ref_flux_contradiction (ell:ℕ) {A B:ℝ} (Ap:0<A) (AB:A≤B)
    (fp : ∀x:ℝ,0<x → 0<refU ell 1 x)
    (barrier : ∀x:ℝ,A≤x → ((ell:ℝ)+2)^2/x-x≤ -1)
    (FB:refFlux ell B<0) : False := by
  let f := refU ell 1
  let F := refFlux ell
  have Bp:=Ap.trans_le AB
  have Fanti : AntitoneOn F (Ici B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici B)
    · intro x hx;exact (refFlux_jet ell (Bp.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (refFlux_jet ell (Bp.trans hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(refFlux_jet ell (Bp.trans hx)).deriv]
      have E := mul_le_mul_of_nonneg_right (barrier x (AB.trans hx.le)) (fp x (Bp.trans hx)).le
      linarith [fp x (Bp.trans hx)]
  let G := fun x:ℝ ↦ f x-F B*log x
  have Gjet (x:ℝ)(xp:0<x) : HasDerivAt G (refD ell 1 x-F B/x) x := by
    have H:=(refU_jet ell 1 x).fun_sub ((hasDerivAt_log xp.ne').const_mul (F B))
    apply H.congr_deriv
    ring
  have Ganti : AntitoneOn G (Ici B) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici B)
    · intro x hx;exact (Gjet x (Bp.trans_le hx)).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      exact (Gjet x (Bp.trans hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      rw [(Gjet x (Bp.trans hx)).deriv]
      apply sub_nonpos.mpr
      apply (le_div_iff₀ (Bp.trans hx)).mpr
      have hx' : B<x := hx
      have hx'' : x∈Ici B := hx'.le
      have E:=Fanti (show B∈Ici B by simp) hx'' hx'.le
      simpa [F,refFlux,mul_comm] using E
  let x := exp (log B+(f B+1)/(-F B))
  have Hlog:log B≤log B+(f B+1)/(-F B) :=
    le_add_of_nonneg_right (div_nonneg (add_nonneg (fp B Bp).le zero_le_one)
      (neg_nonneg.mpr FB.le))
  have Bx:B≤x:=calc
    B=exp (log B):=(exp_log Bp).symm
    _≤exp (log B+(f B+1)/(-F B)):=exp_le_exp.mpr Hlog
  have Gbound:=Ganti (show B∈Ici B by simp) Bx Bx
  have E:F B*log x=F B*log B-(f B+1):=by
    unfold x
    rw [log_exp]
    have Fn:F B≠0:=FB.ne
    field_simp [Fn] <;>ring
  change f x-F B*log x≤f B-F B*log B at Gbound
  rw [E] at Gbound
  linarith [fp x (Bp.trans_le Bx)]

theorem positive_ref_zero (ell:ℕ) : ∃ x>0,refU ell 1 x=0 := by
  by_contra Hno
  have hn (x:ℝ) (xp:0<x) : refU ell 1 x≠0 := fun h ↦ Hno ⟨x,xp,h⟩
  let A : ℝ := ((ell:ℝ)+2)^2+2
  have Ap : 0<A := by unfold A;positivity
  have fp := ref_positive_of_nozero ell hn
  have barrier (x:ℝ) (hx:A≤x) : ((ell:ℝ)+2)^2/x-x≤ -1 := by
    have xp:=Ap.trans_le hx
    have B:((ell:ℝ)+2)^2≤x:=by unfold A at hx;linarith
    have C:((ell:ℝ)+2)^2/x≤1:=(div_le_one xp).mpr B
    have X:2≤x:=by unfold A at hx;nlinarith [sq_nonneg ((ell:ℝ)+2)]
    linarith
  obtain ⟨B,AB,FB⟩:=ref_flux_negative ell Ap fp barrier
  exact ref_flux_contradiction ell Ap AB fp barrier FB

theorem poisson_scale (n:ℕ)(k x:ℝ):
    pWave n 1 (k*x)=pWave n k x:=by
  unfold pWave pKernel
  simp

theorem ref_scale (ell:ℕ)(k x:ℝ):
    refU ell 1 (k*x)=k^(ell+2)*refU ell k x:=by
  unfold refU
  rw [poisson_scale,mul_pow]
  ring

theorem positive_reference_root (ell:ℕ) : ∃ k>0,refU ell k 1=0 := by
  obtain ⟨x,xp,Z⟩:=positive_ref_zero ell
  have E:=ref_scale ell x 1
  rw [mul_one,Z] at E
  exact ⟨x,xp,(mul_eq_zero.mp E.symm).resolve_left (pow_ne_zero _ xp.ne')⟩

theorem positive_reference_neumann (ell:ℕ) : ∃ k>0,refD ell k 1=0 := by
  obtain ⟨x,xp,Z⟩:=positive_ref_zero ell
  have Z0:refU ell 1 0=0:=by simp [refU,zero_pow (by omega:ell+2≠0)]
  obtain ⟨y,hy,D⟩:=exists_deriv_eq_zero xp (refU_cont ell 1).continuousOn (Z0.trans Z.symm)
  rw [(refU_jet ell 1 y).deriv] at D
  have E:(fun t:ℝ ↦ refU ell 1 (y*t))=(fun t ↦ y^(ell+2)*refU ell y t):=funext (ref_scale ell y)
  have J:= (refU_jet ell 1 (y*1)).comp 1 ((hasDerivAt_id (1:ℝ)).const_mul y)
  have K:HasDerivAt (fun t ↦ refU ell 1 (y*t)) (refD ell 1 (y*1)*y) 1 := by simpa using! J
  rw [E] at K
  have Q:=K.unique ((refU_jet ell y 1).const_mul (y^(ell+2)))
  rw [mul_one,D,zero_mul] at Q
  exact ⟨y,hy.1,(mul_eq_zero.mp Q.symm).resolve_left (pow_ne_zero _ hy.1.ne')⟩

#print axioms positive_ref_zero
#print axioms positive_reference_root
#print axioms positive_reference_neumann
end AdS5CFT4.Moduli.UniformShell
