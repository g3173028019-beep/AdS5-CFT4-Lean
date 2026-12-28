import AdS5CFT4.Perturbative.MagnonBoundColorBonds
import AdS5CFT4.Perturbative.MagnonBoundNorm
import AdS5CFT4.Perturbative.DyonicMagnonDictionary

/-! # Three independently constructed charge-Q objects share their observable

The decompactified planar color-exchange eigenwave is genuinely localized
in every relative coordinate, while the center is an unnormalized Bloch
wave. Its one-loop anomalous energy is the first nonzero Taylor coefficient
of the actual oscillator short shell and the independent dyonic string
gives the same finite-momentum mass function in its classical description.
No assumption of existence of the all-loop scattering matrix. -/
noncomputable section
namespace AdS5CFT4.Perturbative.MagnonRep.Cluster
open scoped Topology
open Real Filter
set_option linter.unusedSimpArgs false

theorem exact_color_eigen {n} (p : ℝ) (c : Conf n) :
    2*colorHamiltonian (fun xs=>psi (phase p) (decode xs)) (pos c)=
    ((8*sin (p/2)^2/((n:ℝ)+1):ℝ):ℂ)*psi (phase p) c:=by
  rw [exact_gap_row];simpa only [decode_pos] using planar_one_loop p c

theorem short_jet {Q : ℕ} (P : 0<Q) (p : ℝ) :
    Tendsto (fun g=>(SymmetricOsc.massive Q g p-Q)/g^2) (𝓝[≠] 0) (𝓝 (8*sin (p/2)^2/Q)):=by
  have N : 0<(Q:ℝ):=by exact_mod_cast P
  let m:=SymmetricOsc.massive Q
  have C : Continuous (fun g=>m g p):=by unfold m SymmetricOsc.massive;fun_prop
  have E : Tendsto (fun g=>m g p) (𝓝[≠] 0) (𝓝 (Q:ℝ)):=by
    apply Tendsto.mono_left _ nhdsWithin_le_nhds
    simpa [m,SymmetricOsc.massive,Real.sqrt_sq N.le] using C.tendsto 0
  have R:=(tendsto_const_nhds (x:=16*sin (p/2)^2)).div (E.add_const (Q:ℝ)) (by positivity)
  rw [show 16*sin (p/2)^2/((Q:ℝ)+Q)=8*sin (p/2)^2/Q by field_simp;ring] at R
  apply R.congr';filter_upwards [self_mem_nhdsWithin] with g G
  have S : m g p^2=(Q:ℝ)^2+16*g^2*sin (p/2)^2:=Real.sq_sqrt (by positivity)
  have Z : 0<m g p+Q:=add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) N
  apply (div_eq_div_iff Z.ne' (pow_ne_zero 2 G)).2
  change 16*sin (p/2)^2*g^2=(m g p-(Q:ℝ))*(m g p+Q);nlinarith

theorem localized_dyonic_bridge {n : ℕ} {p g : ℝ} (P : 0<p) (Q : p<2*Real.pi) (G : 0<g) (t : ℝ) :
    let k:=GiantMagnon.Dyonic.actual P Q (((n+1:ℕ):ℝ)/(2*(2*g)*sin (p/2)^2))
    psi (phase p) (⟨0,fun _ : Fin n=>0⟩)=1 ∧
    (∀x:ℤ,Summable fun r : Fin n→ℕ=>Complex.normSq (psi (phase p) ⟨x,r⟩)) ∧
    (∀c:Conf n,2*colorHamiltonian (fun xs=>psi (phase p) (decode xs)) (pos c)=
       ((8*sin (p/2)^2/((n:ℝ)+1):ℝ):ℂ)*psi (phase p) c) ∧
    Tendsto (fun h=>(SymmetricOsc.massive (n+1) h p-((n:ℝ)+1))/h^2) (𝓝[≠] 0) (𝓝 (8*sin (p/2)^2/((n:ℝ)+1))) ∧
    Tendsto (fun R=>GiantMagnon.Dyonic.J 2 3 k (2*g) t (-R) R) atTop (𝓝 ((n:ℝ)+1)) ∧
    Tendsto (fun R=>GiantMagnon.energy (2*g) t (-R) R-GiantMagnon.Dyonic.J 0 1 k (2*g) t (-R) R)
      atTop (𝓝 (SymmetricOsc.massive (n+1) g p)):=by
  obtain ⟨_,A,B⟩:=SymmetricOsc.short_string_match (n:=n+1) (by omega) P Q G t
  rw [SymmetricOsc.mass_n (by omega)] at B
  refine ⟨nonzero_wave ..,fun x=>(normalizable P Q n x).summable,exact_color_eigen p,?_,?_,B⟩
  · simpa only [Nat.cast_add,Nat.cast_one] using short_jet (Q:=n+1) (by omega) p
  · simpa only [Nat.cast_add,Nat.cast_one] using A

end AdS5CFT4.Perturbative.MagnonRep.Cluster
#print axioms AdS5CFT4.Perturbative.MagnonRep.Cluster.localized_dyonic_bridge
