import AdS5CFT4.Perturbative.GiantChordSolution

/-! Within the rigidly rotating R×S³ ansatz, the actual
Nambu–Goto action at fixed angular velocity is minimized
in area by the chord, not merely guessed from its length.
Every regular complex path and continuous phase derivative
is compared using the measured Lorentzian determinant and
the actual complex FTC. -/
noncomputable section
namespace AdS5CFT4.Perturbative.GiantChord
open Real Set MeasureTheory

theorem actual_path_lower (z v:ℝ→ℂ)(χ h:ℝ→ℝ)
    (D:∀s∈Icc 0 1,HasDerivAt z (v s) s)(C:Continuous v)(F:Continuous h)
    (B:∀s∈Icc 0 1,‖z s‖<1)(Q:∀s∈Icc 0 1,HasDerivAt χ (h s) s)
    (T ω t:ℝ)(P:0≤T)(W:0<1-ω^2):
    let x:=fun s=>(z s).re
    let y:=fun s=>(z s).im
    let f:=fun s=>
      let V:=timeTangent x y χ ω t s
      let U:=spaceTangent x y χ ω t s
      T*sqrt ((dot V U)^2-(-1+dot V V)*dot U U)
    T*sqrt (1-ω^2)*‖z 1-z 0‖≤∫s in (0:ℝ)..1,f s:=by
  dsimp only
  let G:=fun s=>density T (z s).re (z s).im (v s).re (v s).im (h s) ω
  have E:∀s∈uIcc (0:ℝ) 1,
      let V:=timeTangent (fun s=>(z s).re) (fun s=>(z s).im) χ ω t s
      let U:=spaceTangent (fun s=>(z s).re) (fun s=>(z s).im) χ ω t s
      T*sqrt ((dot V U)^2-(-1+dot V V)*dot U U)=G s:=by
    intro s S
    have J:s∈Icc (0:ℝ) 1:=by simpa [uIcc_of_le zero_le_one] using S
    have X:HasDerivAt (fun s=>(z s).re) (v s).re s:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (D s J)
    have Y:HasDerivAt (fun s=>(z s).im) (v s).im s:=Complex.imCLM.hasFDerivAt.comp_hasDerivAt s (D s J)
    have A:0<r2 (z s).re (z s).im:=by
      unfold r2
      have H:=B s J
      have K:=Complex.sq_norm (z s)
      rw [Complex.normSq_apply] at K
      nlinarith [norm_nonneg (z s)]
    exact actual_density X Y (Q s J) A T ω t
  rw [intervalIntegral.integral_congr E]
  have I:∀s∈Icc (0:ℝ) 1,T*sqrt (1-ω^2)*‖v s‖≤G s:=by
    intro s S
    have N:‖v s‖=sqrt ((v s).re^2+(v s).im^2):=by
      rw [Complex.norm_def,Complex.normSq_apply];congr 1;ring
    rw [N];exact density_lower _ _ _ _ _ _ _ W.le P
  have Fz:ContinuousOn z (Icc (0:ℝ) 1):=fun s S=>(D s S).continuousAt.continuousWithinAt
  have Gc:ContinuousOn G (Icc (0:ℝ) 1):=by
    have zr:ContinuousOn (fun s=>(z s).re) (Icc (0:ℝ) 1):=Complex.continuous_re.comp_continuousOn Fz
    have zi:ContinuousOn (fun s=>(z s).im) (Icc (0:ℝ) 1):=Complex.continuous_im.comp_continuousOn Fz
    have vr:Continuous (fun s=>(v s).re):=Complex.continuous_re.comp C
    have vi:Continuous (fun s=>(v s).im):=Complex.continuous_im.comp C
    have rr:ContinuousOn (fun s=>r2 (z s).re (z s).im) (Icc (0:ℝ) 1):=
      (continuousOn_const.sub (zr.pow 2)).sub (zi.pow 2)
    have A:ContinuousOn (fun s=>(1-ω^2)*((v s).re^2+(v s).im^2)) (Icc (0:ℝ) 1):=
      ((vr.continuousOn.pow 2).add (vi.continuousOn.pow 2)).const_mul _
    have B:ContinuousOn (fun s=>r2 (z s).re (z s).im*h s+ω*((z s).re*(v s).im-(z s).im*(v s).re)) (Icc (0:ℝ) 1):=
      (rr.mul F.continuousOn).add (((zr.mul vi.continuousOn).sub (zi.mul vr.continuousOn)).const_mul ω)
    exact (Real.continuous_sqrt.comp_continuousOn (A.add (B.pow 2))).const_mul T
  have Z: (∫s in (0:ℝ)..1,v s)=z 1-z 0:=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s S=>D s (by simpa [uIcc_of_le zero_le_one] using S))
      (C.intervalIntegrable _ _)
  calc
    _≤T*sqrt (1-ω^2)*(∫s in (0:ℝ)..1,‖v s‖):=by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg P (sqrt_nonneg _))
      rw [←Z];exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _=∫s in (0:ℝ)..1,T*sqrt (1-ω^2)*‖v s‖:=by rw [intervalIntegral.integral_const_mul]
    _≤_:=intervalIntegral.integral_mono_on zero_le_one (by apply Continuous.intervalIntegrable;fun_prop)
      (Gc.intervalIntegrable_of_Icc zero_le_one) I

#print axioms actual_path_lower
end AdS5CFT4.Perturbative.GiantChord
