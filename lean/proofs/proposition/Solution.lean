-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.FiniteGroups.GeneralizedCayley.TwistedImageNormalizerCriterion

theorem wishpool_solution : wishpool_target_prop := by
  intro G _ _
  have criterion (α : MulAut G) (hα : Function.Involutive α) :
      (∃ W : Subgroup G, (W : Set G) = KhaefiSeiedaliTwistedImage.image α) ↔
        KhaefiSeiedaliTwistedImage.normalizerTest α := by
    simpa only [KhaefiSeiedaliTwistedImage.image, KhaefiSeiedaliTwistedImage.normalizerTest,
      map_inv] using
      D5.S3.FiniteGroups.GeneralizedCayley.TwistedImageNormalizerCriterion.twistedImageIsSubgroupIffNormalizerSections α hα
  exact ⟨fun h α hα => (criterion α hα).mp (h α hα),
    fun h α hα => (criterion α hα).mpr (h α hα)⟩
