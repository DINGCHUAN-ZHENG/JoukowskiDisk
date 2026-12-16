/-
Copyright (c) 2026 Dingchuan Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dingchuan Zheng
-/
module

public import JoukowskiDisk.Coordinates

/-! Global surjectivity, continuity and fibers for the spherical
Joukowski parametrization on the compact unit disk. -/
@[expose] public section
noncomputable section
namespace JoukowskiDisk
open Set Topology Complex
open scoped ComplexConjugate

theorem north_height (p : RoundBase) : p.val.2=1 ↔ p=northBase := by
  constructor
  · intro e;apply Subtype.ext;apply Prod.ext
    · change p.val.1=0
      have f := p.prop;rw [e] at f
      exact Complex.normSq_eq_zero.mp (by linarith)
    · exact e
  · rintro rfl;rfl

theorem sphere_readback {p : RoundBase} (hn : p≠northBase) :
    sphereCoordinate (chartSouth p) 1 (Or.inr one_ne_zero)=p := by
  let t := p.val.2
  let u := p.val.1
  let w := chartSouth p
  have tn : t≠1 := fun h => hn ((north_height p).mp h)
  have nz : (1-t:ℝ)≠0 := sub_ne_zero.mpr tn.symm
  have sn : 1-(t:ℂ)≠0 := by exact_mod_cast nz
  have h : w*(1-(t:ℂ))=u := div_mul_cancel₀ u sn
  have n : Complex.normSq w*(1-t)^2=Complex.normSq u := by
    have g := congrArg Complex.normSq h
    rw [Complex.normSq_mul,show 1-(t:ℂ)=((1-t:ℝ):ℂ) by push_cast;rfl,Complex.normSq_ofReal] at g
    simpa [pow_two] using g
  have pe : Complex.normSq u+t^2=1 := p.prop
  have rel : (Complex.normSq w+1)*(1-t)=2 := by
    apply mul_right_cancel₀ nz
    linear_combination n+pe
  have dn : (Complex.normSq w+1)≠0 := by linarith [Complex.normSq_nonneg w]
  have dc : ((Complex.normSq w:ℂ)+1)*(1-(t:ℂ))=2 := by exact_mod_cast rel
  apply Subtype.ext;apply Prod.ext
  · change 2*w*conj 1/(projectiveDen w 1:ℂ)=u
    rw [projectiveDen,Complex.normSq_one,Complex.ofReal_add,Complex.ofReal_one,map_one,mul_one,div_eq_iff (by exact_mod_cast dn)]
    rw [←h];linear_combination -w*dc
  · change (Complex.normSq w-Complex.normSq 1)/projectiveDen w 1=t
    rw [projectiveDen,Complex.normSq_one,div_eq_iff dn];linarith [rel]

theorem south_separates {p q : RoundBase} (hp : p≠northBase) (hq : q≠northBase) :
    chartSouth p=chartSouth q ↔ p=q := by
  constructor
  · intro e;rw [←sphere_readback hp,←sphere_readback hq,e]
  · exact congrArg _

theorem joukSphere_continuous : Continuous joukSphere := by
  have H : Continuous (fun z : ℂ => projectiveDen (z^2+1) z) :=
    (Complex.continuous_normSq.comp ((continuous_id.pow 2).add continuous_const)).add Complex.continuous_normSq
  have nz (z : ℂ) : projectiveDen (z^2+1) z≠0 := (projectiveDen_pos (by by_cases e : z=0 <;> simp [e])).ne'
  have h : Continuous (fun z : ℂ => (projectiveDen (z^2+1) z:ℂ)) := Complex.continuous_ofReal.comp H
  apply Continuous.subtype_mk
  apply Continuous.prodMk
  · exact (((continuous_const.mul ((continuous_id.pow 2).add continuous_const)).mul Complex.continuous_conj).div h
       (fun z => by change (projectiveDen (z^2+1) z:ℂ)≠0;exact_mod_cast nz z))
  · exact ((Complex.continuous_normSq.comp ((continuous_id.pow 2).add continuous_const)).sub Complex.continuous_normSq).div H nz

theorem joukSphere_surjective (p : RoundBase) : ∃ z : ClosedDisk 1,joukSphere z.val=p := by
  by_cases hn : p=northBase
  · exact ⟨⟨0,by simp⟩,((proj_north ..).mpr rfl).trans hn.symm⟩
  · obtain ⟨z,nz,small,eq⟩ := jouk_surjective (chartSouth p)
    exact ⟨⟨z,small⟩,(south_separates (fun h => nz ((proj_north ..).mp h)) hn).mp ((jouk_chart nz).trans eq)⟩

theorem joukSphere_north (z : ℂ) : joukSphere z=northBase ↔ z=0 := proj_north ..

theorem joukSphere_fibers (z w : ClosedDisk 1) :
    joukSphere z.val=joukSphere w.val ↔ z.val=w.val ∨ (‖w.val‖=1 ∧ z.val=conj w.val) := by
  by_cases nz : z.val=0
  · have n : joukSphere z.val=northBase := (proj_north ..).mpr nz
    rw [n,eq_comm,joukSphere_north]
    simp [nz,eq_comm]
    intro _ eq;simpa using congrArg (starRingEnd ℂ) eq.symm
  by_cases nw : w.val=0
  · have n : joukSphere w.val=northBase := (proj_north ..).mpr nw
    rw [n,joukSphere_north];simp [nw,nz]
  rw [←south_separates (fun h => nz ((joukSphere_north _).mp h)) (fun h => nw ((joukSphere_north _).mp h)),jouk_chart nz,jouk_chart nw,jouk_eq nz nw]
  apply or_congr_right
  constructor
  · intro e
    have x : ‖z.val‖*‖w.val‖=1 := by simpa [norm_mul] using congrArg norm e
    have w1 : ‖w.val‖=1 := le_antisymm w.prop (by nlinarith [mul_le_mul_of_nonneg_right z.prop (norm_nonneg w.val)])
    refine ⟨w1,mul_right_cancel₀ nw ?_⟩
    rw [e,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,w1];norm_num
  · rintro ⟨w1,h⟩;rw [h,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,w1];norm_num

end JoukowskiDisk
