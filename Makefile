NAMES = $(shell find src/ -type f -name "Ex[0-9][0-9].agda" -printf "%f\n" | sort)
BINS  = $(NAMES:%.agda=build/%)

build/%:	src/%.agda | build/
					agda --compile $<
					mv $(subst build/,src/,$@) build/

all: $(BINS)

build/:
				mkdir build/

clean:
	rm -f $(shell find src/ -type f -name "*.agdai")
	rm -rf src/MAlonzo/
	rm -rf _build/
fclean: clean
	rm -f $(BINS)

rm-bins:
	rm -f $(BINS)
re: rm-bins all

.PHONY: all clean fclean rm-bins re
