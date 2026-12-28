import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.IntermediateValue

/-! Caron-Huot--Henn arXiv:1408.0296v2, (10)--(11): for the selected
planar massive-W amplitude with two equal masses m, j(s)+1=-Γ(φ),
s=4m²sin²(φ/2), bound poles have j(E²)+1=n. These physical
relations and the finite-coupling static-potential limit of the cusp
are inputs. Here prove genuine high-integer root existence, threshold
convergence of *every* physical root sequence and the Rydberg coefficient.
No monotonicity, uniqueness, complete QSC, or all-state pole assertion. -/
noncomputable section
namespace AdS5CFT4.Moduli.CoulombReggeRydberg
open Real Filter Set
open scoped Topology

def reggePower (Γ:ℝ→ℝ)(δ:ℝ):ℝ:= -Γ (π-δ)
def energy (m δ:ℝ):ℝ:=2*m*cos (δ/2)

theorem actual_invariant (m δ:ℝ):energy m δ ^ 2=4*m^2*sin ((π-δ)/2)^2:=by
 unfold energy
 rw [show (π-δ)/2=π/2-δ/2 by ring,Real.sin_pi_div_two_sub]
 ring

theorem actual_bound_energy {m δ:ℝ}(mp:0<m)(d:δ∈Ioo (0:ℝ) π):
 0<energy m δ ∧ energy m δ<2*m:=by
 have p:0<cos (δ/2):=Real.cos_pos_of_mem_Ioo ⟨by linarith [d.1,Real.pi_pos],by linarith [d.2]⟩
 have q:0<sin (δ/4):=Real.sin_pos_of_pos_of_lt_pi (by linarith [d.1]) (by linarith [d.2,Real.pi_pos])
 have c:cos (δ/2)=1-2*sin (δ/4)^2:=by rw [show δ/2=2*(δ/4) by ring,Real.cos_two_mul_eq_one_sub]
 have t:cos (δ/2)<1:=by rw[c]; nlinarith [pow_pos q 2]
 unfold energy
 exact ⟨mul_pos (by positivity) p,by simpa using mul_lt_mul_of_pos_left t (show 0<2*m by positivity)⟩

theorem regge_diverges {Γ:ℝ→ℝ}{C:ℝ}(cp:0<C)
 (h:Tendsto (fun δ=>δ*reggePower Γ δ) (𝓝[>] 0) (𝓝 C)):
 Tendsto (reggePower Γ) (𝓝[>] 0) atTop:=by
 apply tendsto_atTop.2; intro b
 have bp:0<max b 1:=zero_lt_one.trans_le (le_max_right _ _)
 have sm:0<C/(2*max b 1):=by positivity
 filter_upwards [h.eventually_const_lt (show C/2<C by linarith),
    (eventually_lt_nhds sm).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with δ hδ hi (dp:0<δ)
 have M:δ*max b 1<C/2:=by
   have Q:δ*(2*max b 1)<C:=(lt_div_iff₀ (show 0<2*max b 1 by positivity)).mp hi
   nlinarith only [Q]
 have H : max b 1 < reggePower Γ δ := by
   by_contra! T
   exact (not_le_of_gt (M.trans hδ)) (mul_le_mul_of_nonneg_left T dp.le)
 exact (le_max_left b 1).trans H.le

/-- IVT for all sufficiently high integer Regge powers, even if the
exact finite-coupling trajectory is not monotone. -/
theorem actual_large_root {Γ:ℝ→ℝ}{C:ℝ}(cp:0<C)
 (cc:ContinuousOn (reggePower Γ) (Ioc 0 π))
 (h:Tendsto (fun δ=>δ*reggePower Γ δ) (𝓝[>] 0) (𝓝 C)):
 ∀ᶠ n:ℕ in atTop, ∃ δ∈Ioo (0:ℝ) π,reggePower Γ δ=n:=by
 let b:ℝ:=π/2
 have bp:0<b:=by dsimp[b]; positivity
 have bπ:b<π:=by dsimp[b]; linarith [Real.pi_pos]
 have N:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 filter_upwards [N.eventually (eventually_ge_atTop (reggePower Γ b))] with n hn
 have U:∀ᶠ a in 𝓝[>] (0:ℝ), (n:ℝ)≤reggePower Γ a:=
   (regge_diverges cp h).eventually (eventually_ge_atTop (n:ℝ))
 obtain ⟨a,ha,haB⟩:=(U.and (Ioo_mem_nhdsGT bp)).exists
 have cont:ContinuousOn (reggePower Γ) (Icc a b):=cc.mono fun x hx=>⟨haB.1.trans_le hx.1,hx.2.trans bπ.le⟩
 obtain ⟨d,hd,hdn⟩:=intermediate_value_Icc' haB.2.le cont ⟨hn,ha⟩
 exact ⟨d,⟨haB.1.trans_le hd.1,hd.2.trans_lt bπ⟩,hdn⟩

/-- Any physical root sequence must approach the endpoint: bounded
continuous cusp on each compact subinterval away from δ=0. -/
theorem every_root_angle {Γ:ℝ→ℝ}(cc:ContinuousOn (reggePower Γ) (Ioc 0 π))
 (δ:ℕ→ℝ)(roots:∀ᶠ n in atTop,δ n∈Ioo (0:ℝ) π ∧ reggePower Γ (δ n)=n):
 Tendsto δ atTop (𝓝[>] 0):=by
 have N:Tendsto (fun n:ℕ=>(n:ℝ)) atTop atTop:=tendsto_natCast_atTop_atTop
 apply tendsto_nhdsWithin_iff.mpr;constructor
 · apply tendsto_order.mpr;constructor
   · intro b hb
     filter_upwards [roots] with n hn
     exact hb.trans hn.1.1
   · intro b hb
     have cont:ContinuousOn (reggePower Γ) (Icc b π):=cc.mono fun x hx=>⟨hb.trans_le hx.1,hx.2⟩
     obtain ⟨M,HM⟩:=isCompact_Icc.bddAbove_image cont
     filter_upwards [roots,N.eventually (eventually_gt_atTop M)] with n rn hn
     by_contra! B
     have P:=HM ⟨δ n,⟨B,rn.1.2.le⟩,rfl⟩
     change reggePower Γ (δ n)≤M at P
     rw [rn.2] at P
     exact (not_lt_of_ge P) hn
 · filter_upwards [roots] with n hn
   exact hn.1.1

theorem sinc_quarter:Tendsto (fun δ:ℝ=>sin (δ/4)/δ) (𝓝[>] 0) (𝓝 (1/4)):=by
 have A:Tendsto (fun δ:ℝ=>δ/4) (𝓝[>] 0) (𝓝[≠] 0):=by
   apply tendsto_nhdsWithin_iff.mpr;constructor
   · simpa using (tendsto_id.div_const (4:ℝ)).mono_left
       (nhdsWithin_le_nhds (s:=Ioi (0:ℝ)) (a:=0))
   · filter_upwards [self_mem_nhdsWithin] with δ (dp:0<δ)
     exact (div_pos dp (by norm_num)).ne'
 have H:=(Real.tendsto_sin_div_nhdsNE_zero.comp A).const_mul (1/4:ℝ)
 simp only [mul_one] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with δ (dp:0<δ)
 change (1/4)*(sin (δ/4)/(δ/4))=sin (δ/4)/δ
 field_simp [dp.ne'] <;> ring

theorem actual_scaled_binding {Γ:ℝ→ℝ}{C:ℝ}
 (h:Tendsto (fun δ=>δ*reggePower Γ δ) (𝓝[>] 0) (𝓝 C))(m:ℝ):
 Tendsto (fun δ=>reggePower Γ δ^2*(2*m-energy m δ)) (𝓝[>] 0) (𝓝 (m*C^2/4)):=by
 have H:=((h.pow 2).mul (sinc_quarter.pow 2)).const_mul (4*m)
 rw [show 4*m*(C^2*(1/4)^2)=m*C^2/4 by ring] at H
 apply H.congr'
 filter_upwards [self_mem_nhdsWithin] with δ (dp:0<δ)
 change 4*m*((δ*reggePower Γ δ)^2*(sin (δ/4)/δ)^2)=_
 unfold energy
 rw [show δ/2=2*(δ/4) by ring,Real.cos_two_mul_eq_one_sub]
 field_simp [dp.ne'] <;> ring

/-- Not merely an expansion at a conjectured root. Every physical
high-principal-number sequence obeys this exact limiting coefficient. -/
theorem actual_Rydberg {Γ:ℝ→ℝ}{C:ℝ}
 (cc:ContinuousOn (reggePower Γ) (Ioc 0 π))
 (h:Tendsto (fun δ=>δ*reggePower Γ δ) (𝓝[>] 0) (𝓝 C))(m:ℝ)
 (δ:ℕ→ℝ)(roots:∀ᶠ n in atTop,δ n∈Ioo (0:ℝ) π ∧ reggePower Γ (δ n)=n):
 Tendsto (fun n:ℕ=> (n:ℝ)*δ n) atTop (𝓝 C) ∧
 Tendsto (fun n:ℕ=>(n:ℝ)^2*(2*m-energy m (δ n))) atTop (𝓝 (m*C^2/4)):=by
 have A:=every_root_angle cc δ roots
 constructor
 · apply (h.comp A).congr'
   filter_upwards [roots] with n hn
   change δ n*reggePower Γ (δ n)=(n:ℝ)*δ n
   rw [hn.2];ring
 · apply ((actual_scaled_binding h m).comp A).congr'
   filter_upwards [roots] with n hn
   change reggePower Γ (δ n)^2*(2*m-energy m (δ n))=_
   rw [hn.2]

/-- These substitutions use static potential coefficients, not a
claim of a finite-coupling exact interpolation formula for C. Weak
input λ/(4π) is CHH (13); classical strong input is the independently
measured Localization.QuarkPotential.quark_antiquark_potential. -/
theorem actual_classical_coefficients (m lam:ℝ)(lp:0≤lam):
 m*(lam/(4*π))^2/4=m*lam^2/(64*π^2) ∧
 m*(4*π^2*sqrt lam/(Real.Gamma (1/4))^4)^2/4=
  4*m*π^4*lam/(Real.Gamma (1/4))^8:=by
 have g0:Real.Gamma (1/4)≠0 := (Real.Gamma_pos_of_pos (by norm_num: (0:ℝ)<1/4)).ne'
 constructor
 · field_simp [Real.pi_ne_zero] <;> ring
 · rw [div_pow,mul_pow,mul_pow,sq_sqrt lp]
   field_simp [g0] <;>ring

#print axioms actual_invariant
#print axioms actual_bound_energy
#print axioms actual_large_root
#print axioms every_root_angle
#print axioms actual_Rydberg
#print axioms actual_classical_coefficients
end AdS5CFT4.Moduli.CoulombReggeRydberg
