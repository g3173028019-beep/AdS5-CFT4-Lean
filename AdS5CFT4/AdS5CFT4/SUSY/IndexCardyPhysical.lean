import AdS5CFT4.SUSY.IndexCardyClump
import AdS5CFT4.SUSY.IndexEntropy
/-! Physical balanced fugacities rather than the independently damped
auxiliary trace. Establish absolute convergence for every positive
temperature parameter, identify all winding terms and the actual leading
homogeneous Cardy free energy. The Haar integral, oscillatory saddle
dominance and non-perturbative inverse Laplace contour remain separate. -/
noncomputable section
namespace AdS5CFT4.SUSY.IndexCardy
open Real Finset Filter IndexHaar IndexBernoulli OneLetter
open scoped Topology
def Yi (μ z:Fin 3→ℂ)(β:ℝ)(i:Fin 3):ℂ:=z i*damp (μ i) β
theorem balance_fugacity (v w:ℂ)(μ z:Fin 3→ℂ)(β:ℝ)
    (B:z 0*z 1*z 2=1)(M:μ 0+μ 1+μ 2=v+w):
    Yi μ z β 0*Yi μ z β 1*Yi μ z β 2=damp v β*damp w β:=by
  unfold Yi
  calc _=(z 0*z 1*z 2)*(damp (μ 0) β*damp (μ 1) β*damp (μ 2) β):=by ring
       _=_:=by rw [B,one_mul];unfold damp;rw [←Complex.exp_add,←Complex.exp_add,←Complex.exp_add];congr 1;linear_combination -(β:ℂ)*M
theorem actual_windings (v w:ℂ)(μ z:Fin 3→ℂ)(β:ℝ)(n:ℕ):
    g v w μ z n (β*n)=f (damp v β^n) (damp w β^n) (fun i=>Yi μ z β i^n):=by
  unfold g;rw [winding,winding];congr 1;funext i;simp [species,Yi,winding,mul_pow]
theorem absolute_trace {N:ℕ}{v w:ℂ}{μ z:Fin 3→ℂ}{d β:ℝ}
    (hd:0<d)(hb:0<β)(Mv:d≤v.re)(Mw:d≤w.re)(Mμ:∀i,d≤(μ i).re)
    (unit:∀i,‖z i‖=1)(U:Tor N):
    Summable (fun n:ℕ=>‖g v w μ z n (β*n)*adj (n:ℤ) U/(n:ℂ)‖):=by
  let C:ℝ:=10/d^2*((N:ℝ)^2+1)/β^2
  have maj:Summable (fun n:ℕ=>C*(1/(n:ℝ)^3)):=(Real.summable_one_div_nat_pow.mpr (by decide:1<3)).mul_left _
  apply maj.of_norm_bounded
  intro n
  rcases n with _|n
  · simp
  let t:ℝ:=β*(n.succ:ℝ)
  have T:0<t:=mul_pos hb (by positivity)
  have D(c:ℂ)(h:d≤c.re):‖damp c t‖≤exp (-(d*t)):=by
    rw [norm_damp,exp_le_exp];nlinarith [mul_nonneg T.le (sub_nonneg.mpr h)]
  have UZ(i:Fin 3):‖species μ z n.succ t i‖≤exp (-(d*t)):=by
    simp only [species,norm_mul,norm_pow,unit,one_pow,one_mul];exact D _ (Mμ i)
  have G:=fBound d t hd T _ _ _ (D _ Mv) (D _ Mw) UZ
  change t^2*‖g v w μ z n.succ t‖≤_ at G
  change ‖‖g v w μ z n.succ t*adj (n.succ:ℤ) U/(n.succ:ℂ)‖‖≤_
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  simp only [norm_div,norm_mul,Complex.norm_natCast]
  have J:0<(n.succ:ℝ):=by positivity
  calc _=(t^2*‖g v w μ z n.succ t‖*‖adj (n.succ:ℤ) U‖)/(β^2*(n.succ:ℝ)^3):=by
          dsimp [t];field_simp [hb.ne',J.ne'] <;>ring
       _≤10/d^2*((N:ℝ)^2+1)/(β^2*(n.succ:ℝ)^3):=
          div_le_div_of_nonneg_right (mul_le_mul G (adj_bound _ _) (norm_nonneg _) (by positivity)) (by positivity)
       _=_:=by unfold C;ring
/-- Physical logarithmic chemical potentials. p=e^{u}, q=e^{v};
the selected sheet x+y+z=1 gives the balancing constant 2πi. -/
def chem (v w:ℂ)(μ:Fin 3→ℂ)(x y z β:ℝ):IndexEntropy.Chem:=
  ⟨2*(π:ℂ)*Complex.I*x-(β:ℂ)*μ 0,2*(π:ℂ)*Complex.I*y-(β:ℂ)*μ 1,
  2*(π:ℂ)*Complex.I*z-(β:ℂ)*μ 2,-(β:ℂ)*v,-(β:ℂ)*w⟩
theorem physical_sheet (v w:ℂ)(μ:Fin 3→ℂ){x y z:ℝ}(B:x+y+z=1)
    (M:μ 0+μ 1+μ 2=v+w)(β:ℝ):
    IndexEntropy.sheet (chem v w μ x y z β)=2*(π:ℂ)*Complex.I:=by
  have BC:(x:ℂ)+(y:ℂ)+(z:ℂ)=1:=by exact_mod_cast B
  simp [chem,IndexEntropy.sheet]
  linear_combination (2*(π:ℂ)*Complex.I)*BC-(β:ℂ)*M
theorem scaled_free (N:ℕ)(v w:ℂ)(V:v≠0)(W:w≠0)(μ:Fin 3→ℂ)(x y z:ℝ):
    Tendsto (fun β:ℝ=>(β:ℂ)^2*IndexEntropy.free (-((N:ℂ)^2-1)/2)
      (chem v w μ x y z β)) (𝓝[>] 0)
      (𝓝 ((((N:ℂ)^2-1)/(v*w))*(4*(π:ℂ)^3*Complex.I*(x*y*z:ℝ)))):=by
  let H:ℝ→ℂ:=fun β=>(-((N:ℂ)^2-1)/2)*(2*(π:ℂ)*Complex.I*x-(β:ℂ)*μ 0)*
    (2*(π:ℂ)*Complex.I*y-(β:ℂ)*μ 1)*(2*(π:ℂ)*Complex.I*z-(β:ℂ)*μ 2)/(v*w)
  have c:Continuous H:=by dsimp [H];fun_prop
  have T:Tendsto H (𝓝[>] (0:ℝ)) (𝓝 (H 0)):=c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have E:H 0=(((N:ℂ)^2-1)/(v*w))*(4*(π:ℂ)^3*Complex.I*(x*y*z:ℝ)):=by
    simp [H];push_cast;have I3:Complex.I^3= -Complex.I:=by rw [pow_succ,Complex.I_sq];ring
    field_simp [V,W] <;>ring_nf <;>rw [Complex.I_sq] <;>ring
  rw [E] at T
  apply T.congr'
  filter_upwards [self_mem_nhdsWithin] with β hb
  have hb':(β:ℂ)≠0:=Complex.ofReal_ne_zero.mpr hb.ne'
  simp [H,IndexEntropy.free,chem]
  field_simp [hb',V,W] <;>ring
#print axioms balance_fugacity
#print axioms absolute_trace
#print axioms physical_sheet
#print axioms scaled_free
end AdS5CFT4.SUSY.IndexCardy
