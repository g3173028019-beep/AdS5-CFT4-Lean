import AdS5CFT4.Protected.VectorWittenParameters
import AdS5CFT4.Protected.VectorScaleMellin
/-! # The same sourced Maxwell field has a genuine spin-one Mellin residue
From the actual current contraction and its four absolutely integrable
scalar diagrams, the shape is the variation under the 13,24 vs. 14,23
distance dilation. Combining the position-space reduction and the positive
real Mellin transform yields the antisymmetric numerator 4(t−k). -/
noncomputable section
namespace AdS5CFT4.Protected.Witten.VectorExchange
open Real MeasureTheory Set Filter Contact Four Mellin BFExchange
open scoped Topology

private lemma mark_L1 (h l:Bool) {a b c e:E4} (hs:separated a b c e):
    Integrable (projectMark h l a b c e) triples:=by
  have hn:halfSpace 4≠0:=by intro v;have L:=four_pos (d:=2) (by norm_num) hs;unfold D at L;simp [v] at L
  have d:choice h a c≠choice l b e:=by cases h <;> cases l <;> simp [choice,hs.1,hs.2.2.1,hs.2.2.2.1.symm,hs.2.2.2.2.2]
  have hp:∀ᵐ X:Point 4 ∂halfSpace 4,0<term h l a b c e X:=by
    filter_upwards [Derivative.positive_height] with X hz
    have e:=Derivative.eta_pos d hz;unfold term exchangeDensity Kraw;positivity
  have V:0<∫ X,term h l a b c e X ∂halfSpace 4:=by
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ h=>h.le) (termL1 h l hs)).mpr
    have full:Function.support (term h l a b c e) =ᵐ[halfSpace 4] univ:=
       hp.mono fun X y=>by simp [Function.mem_support,y.ne']
    rw [measure_congr full];exact Measure.measure_univ_pos.mpr hn
  apply Integrable.of_integral_ne_zero;intro H;rw [real_projectMark h l hs,H,mul_zero] at V;linarith

private def rawMark (s:Six) (a:Shape):=s.ab*a.1-s.ae*a.2.2-s.bc*a.1*a.2.1+s.ce*a.2.1*a.2.2
private def rawSpin (s:Six) (a:Shape):=rawMark s a/s.rawQ a*(a.2.1/(s.be*s.rawQ a^3))

private lemma convert_mark (s:Six) (a:Shape):
    rawMark s (s.sy*a.1,(s.sz*a.2.1,s.sx*a.2.2))=
    s.F*(VectorScale.plus a-VectorScale.minus s.crossV a):=by
  unfold rawMark VectorScale.plus VectorScale.minus Six.sy Six.sz Six.sx Six.F Six.crossV;dsimp
  field_simp [s.h1.ne',s.h4.ne',s.h6.ne'] <;> ring

private lemma normalize (s:Six) :
    (∫ u,rawSpin s u ∂triples)=(s.ab*s.ce)⁻¹^2*(∫ a,
      (VectorScale.plus a-VectorScale.minus s.crossV a)/VectorScale.scaledQ 1 s.crossU s.crossV a*
      VectorScale.rawShape s.crossU s.crossV a ∂triples):=by
  have F:0<s.F:=div_pos (mul_pos s.h1 s.h2) s.h4
  have U:0<s.crossU:=div_pos (mul_pos s.h2 s.h5) (mul_pos s.h1 s.h6)
  have V:0<s.crossV:=div_pos (mul_pos s.h3 s.h4) (mul_pos s.h1 s.h6)
  have K:s.sy*s.sz*s.sx*s.sz/(s.be*s.F^3)=(s.ab*s.ce)⁻¹^2/s.crossU:=by
    unfold Six.sy Six.sz Six.sx Six.F Six.crossU;field_simp [s.h1.ne',s.h2.ne',s.h4.ne',s.h5.ne',s.h6.ne'] <;> ring
  rw [diagonal_integral (A:=s.sy) (B:=s.sz) (C:=s.sx) (div_pos s.h2 s.h4) (div_pos s.h1 s.h4) (div_pos s.h2 s.h6),←integral_const_mul]
  apply integral_congr_ae;filter_upwards [cone_ae] with a ha
  obtain ⟨y,z,x⟩:=ha;simp only [mem_Ioi] at *
  let Q:=Mellin.Q s.crossU s.crossV a.2.2 a.1 a.2.1
  have q:0<Q:=by unfold Q Mellin.Q;positivity
  unfold rawSpin VectorScale.rawShape;rw [convert_mark s a,s.qcal a,VectorScale.baseQ];dsimp only
  change (s.sy*s.sz*s.sx)*(s.F*_/(s.F*Q)*(s.sz*a.2.1/(s.be*(s.F*Q)^3)))= (s.ab*s.ce)⁻¹^2*(_/Q*(a.2.1/(s.crossU*Q^3)))
  calc _=(s.sy*s.sz*s.sx*s.sz/(s.be*s.F^3))*((VectorScale.plus a-VectorScale.minus s.crossV a)*a.2.1/Q^4):=by
          field_simp [F.ne',s.h5.ne',q.ne'] <;> ring
       _=_:=by rw [K];field_simp [q.ne',U.ne'] <;> ring

theorem physical_vector {x y w v:E4} (h:separated x y w v):
    vectorDiagram x w y v=((dist x w*dist y v)^2)⁻¹^2 *
      VectorScale.spinProfile (U x y w v) (V x y w v):=by
  have H:separated x w y v:=⟨h.2.1,h.1,h.2.2.1,h.2.2.2.1.symm,h.2.2.2.2.2,h.2.2.2.2.1⟩
  let s:=distances h
  have D (u:Shape):projectiveQ x w y v u=s.rawQ u:=by unfold projectiveQ pairsQ coords s distances Six.rawQ;dsimp;ring
  have A (a:Shape):alt (fun j k=>projectMark j k x w y v a)/(dist w v^2)=rawSpin s a:=by
    unfold alt projectMark shapeM tagM choice rawSpin rawMark;dsimp only
    rw [D];unfold s distances;dsimp [coords];rw [dist_comm y w];ring
  have S : alt (fun j k=>∫ a,projectMark j k x w y v a ∂triples)=
      ∫ a,alt (fun j k=>projectMark j k x w y v a) ∂triples :=by
    unfold alt;dsimp only
    have L:=integral_add (((mark_L1 true true H).sub (mark_L1 true false H)).sub (mark_L1 false true H)) (mark_L1 false false H)
    have J:=integral_sub ((mark_L1 true true H).sub (mark_L1 true false H)) (mark_L1 false true H)
    have K:=integral_sub (mark_L1 true true H) (mark_L1 true false H)
    simp only [Pi.add_apply,Pi.sub_apply] at L J K;rw [L,J,K]
  have C:vectorDiagram x w y v= -(3*π^2/2)*(∫ a,rawSpin s a ∂triples):=by
    rw [genuine_reduction H];simp_rw [real_projectMark _ _ H]
    rw [←integral_congr_ae (Eventually.of_forall A),integral_div,←S];unfold alt;ring
  have U1:s.crossU=U x y w v:=by unfold s distances Six.crossU U;dsimp;ring
  have V1:s.crossV=V x y w v:=by unfold s distances Six.crossV V;dsimp;rw [dist_comm w y];ring
  rw [C,normalize,U1,V1]
  have ee (a:Shape):VectorScale.spinShape (U x y w v) (V x y w v) a=
      -6*((VectorScale.plus a-VectorScale.minus (V x y w v) a)/VectorScale.scaledQ 1 (U x y w v) (V x y w v) a*
       VectorScale.rawShape (U x y w v) (V x y w v) a):=by unfold VectorScale.spinShape;ring
  unfold VectorScale.spinProfile;simp_rw [ee];rw [integral_const_mul]
  change _*((dist x w^2*dist y v^2)⁻¹^2*_)=_;rw [←mul_pow];ring

theorem spin_one_residue (t:ℝ):
    Tendsto (fun s:ℝ=>(s-1)*(4*(t-(2-s-t))*barePole s)) (𝓝[>] 1) (𝓝 (π^2/2*(2*t-1))):=by
  have E:(fun s:ℝ=>(s-1)*(4*(t-(2-s-t))*barePole s))=(fun s=>4*(t-(2-s-t))*((s-1)*barePole s)):=by funext s;ring
  rw [E];have C:ContinuousAt (fun s:ℝ=>4*(t-(2-s-t))) 1:=by fun_prop
  convert (C.tendsto.mono_left nhdsWithin_le_nhds).mul residue using 2 <;> ring
end AdS5CFT4.Protected.Witten.VectorExchange
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.physical_vector
#print axioms AdS5CFT4.Protected.Witten.VectorExchange.spin_one_residue
